# Árvores Binárias de Busca em Coq/Rocq (`bst.v`)

Este documento explica, passo a passo e de forma direta, as **9 provas** desenvolvidas em [bst.v](bst.v) sobre **Árvores Binárias de Busca (BST)**. Todas as explicações combinam a intuição lógica da estrutura de dados, o funcionamento das táticas no Coq/Rocq e os pontos de atenção essenciais para revisar ou apresentar o trabalho com segurança.

---

## Estruturas e Ferramentas Base de `bst.v`

Antes de entrar nas questões, vale ter clara a função de cada definição usada ao longo das provas:

- **Tipo `tree V` e `empty_tree` (`bst.v`, linhas 31–33 e 54):**  
  Uma árvore binária que guarda pares chave/valor (`key := nat`, valor de tipo `V`) tem dois construtores: `E` (árvore vazia) e `T l k v r` (nó com subárvore esquerda `l`, chave `k`, valor `v` e subárvore direita `r`). `empty_tree` é apenas uma definição (`Definition`) para `E`.
- **Notações de comparação (`bst.v`, linhas 5–6):**  
  `a >=? b` é definida como `Nat.leb b a`, e `a >? b` como `Nat.ltb b a` (`b <? a`). Por causa dessa notação, o Coq muitas vezes exibe `k <? y` na janela de metas como `y >? k` — trata-se exatamente da mesma comparação booleana.
- **Propriedade em todos os nós — `ForallT` (`bst.v`, linhas 66–70):**  
  É uma função recursiva (`Fixpoint`) que expressa que um predicado `P : key -> V -> Prop` vale em todos os nós da árvore. Na árvore vazia `E`, retorna `True` (verdadeiro por vacuidade). Em um nó `T l k v r`, reduz para a conjunção `P k v /\ ForallT P l /\ ForallT P r`.
- **Invariante de Árvore Binária de Busca — `BST` (`bst.v`, linhas 91–98):**  
  É um predicado indutivo (`Inductive`) com duas regras:
  - `BST_E`: toda árvore vazia `E` é uma BST.
  - `BST_T`: uma árvore não vazia `T l x v r` é uma BST quando todas as chaves de `l` são menores que `x`, todas as chaves de `r` são maiores que `x`, e ambas as subárvores `l` e `r` também são `BST`.
- **Operações sobre a árvore:**
  - `bound x t` (linhas 110–116): retorna `true` se a chave `x` existe em `t`, e `false` caso contrário.
  - `lookup d x t` (linhas 122–128): retorna o valor associado à chave `x` em `t`, ou o valor padrão (`default`) `d` se `x` não existir.
  - `insert x v t` (linhas 166–172): insere `(x, v)` na posição adequada da árvore, ou atualiza o valor se a chave `x` já estiver presente.
  - `remove_min l k v r` (linhas 440–446): recebe os componentes de uma árvore não vazia `T l k v r` e devolve uma tripla `(m, w, t')`, em que `m` é a menor chave, `w` é seu valor e `t'` é a árvore resultante sem esse nó.
  - `delete x t` (linhas 451–462): remove a chave `x` usando a **remoção de Hibbard** (ao remover a raiz quando há subárvore direita, promove o menor elemento da direita via `remove_min`).
- **Táticas e lemas auxiliares:**
  - `inv H` (linha 102): executa `inversion H; clear H; subst`. Serve para abrir hipóteses indutivas (como `BST`) ou igualdades de tuplas, limpando e substituindo igualdades automaticamente.
  - `bdestruct X` (linhas 217–223): além de dividir uma expressão booleana (`=?`, `<=?`, `<?`) em `true` e `false`, adiciona ao contexto a relação matemática equivalente (`=`, `<=`, `<`, etc.), permitindo que a tática aritmética `lia` raciocine sobre os números.
  - `bdall` (linhas 375–376): automatiza provas com vários desvios condicionais repetindo `simpl`, `bdestruct_guard`, `try lia` e `auto`.
  - `ForallT_impl` (linhas 476–481): garante que, se uma propriedade `P` implica uma propriedade `Q` para qualquer par `(k, v)` e todos os nós de `t` satisfazem `P`, então todos os nós de `t` também satisfazem `Q`.

---

## Questão 1 — `empty_tree_BST`

**Enunciado (`bst.v`, linhas 245–246):**  
Provar que uma árvore vazia (de qualquer tipo `V`) satisfaz o invariante `BST`: `forall (V : Type), BST (@empty_tree V)`.

### Explicação lógica

Esta prova não utiliza indução porque trata diretamente do **caso base** das árvores binárias de busca.

- **Caso Base (único caso — árvore vazia):**  
  Começamos com `intros V.`, introduzindo `V` como uma variável de tipo arbitrária para provar o teorema para qualquer tipo de valor possível. Em seguida, aplicamos `apply BST_E.`. Por definição (`Definition empty_tree := E`), `@empty_tree V` e `E` são definicionalmente iguais. O Coq expande `empty_tree` automaticamente durante o `apply` (sem precisar escrever `unfold empty_tree`), compara o objeto vazio com o construtor `BST_E` e reconhece que as definições coincidem. Como `BST_E` não possui premissas nem parâmetros extras a provar, a demonstração termina imediatamente.

Do ponto de vista lógico, uma árvore vazia satisfaz a definição de BST **por vacuidade**, pois não há nenhum nó capaz de violar a regra de ordenação. Do ponto de vista de projeto, esse teorema conecta a interface pública `empty_tree` ao construtor interno `E`, permitindo provar propriedades futuras usando `empty_tree` sem expor sua implementação.

### Código em `bst.v` (linhas 245–252)

```coq
Theorem empty_tree_BST : forall (V : Type),
    BST (@empty_tree V).
Proof.
  (* Introduz V como variável para provar o teorema usando V como exemplo. Ao aplicar a definição de
  BST_E (vazia), o coq compara o objeto em questão (vazio) com o construtor de árvores binárias de busca,
  reconhece que as defnições são iguais e, como não há parâmetros extras, a prova está concluída.*) 
  intros V. apply BST_E.
Qed.
```

---

## Questão 2 — `ForallT_insert`

**Enunciado (`bst.v`, linhas 260–262):**  
Provar que, se todos os nós de `t` satisfazem uma propriedade `P` e o par `(k, v)` também a satisfaz, então todos os nós de `insert k v t` satisfazem `P`.

### Explicação lógica

Introduzimos as variáveis e hipóteses iniciais: `V` é o tipo dos valores da árvore, `P` é a propriedade qualquer sobre pares `(chave, valor)`, `t` é a árvore em questão, `H1` é a hipótese de que todos os nós de `t` satisfazem `P`, `k` é a chave, `v` é o valor e `H2` é a hipótese de que `(k, v)` satisfaz `P`.

Como `insert` e `ForallT` são funções recursivas (`Fixpoint`) definidas por casamento de padrão na estrutura de `t`, não faz sentido expandir `insert` com `unfold` e tentar usar `destruct` sobre a função: o caminho natural é fazer **indução estrutural em `t`**. Na escrita do `induction`, o construtor `T` recebe 4 campos (`l'`, `y'`, `v'`, `r'`) e o Coq gera automaticamente uma hipótese de indução logo após cada subárvore recursiva, totalizando **6 nomes**: `induction t as [| l' IHl y' v' r' IHr].`. Se algum nome for omitido (por exemplo, escrevendo apenas 5 nomes), todas as variáveis subsequentes ficam deslocadas — fazendo com que a hipótese de indução da esquerda receba o nome pensado para a chave, a chave receba o nome do valor, e assim por diante.

- **Caso Base (`t = E` — árvore vazia):**  
  Quando `t` é vazia, `insert k v E` produz a árvore unitária `T E k v E`. Reduzindo com `simpl.`, `ForallT P (T E k v E)` se transforma em `P k v /\ True /\ True`. Como `H2` garante `P k v`, a tática `auto.` fecha o caso base imediatamente.

- **Passo Indutivo (`t = T l' y' v' r'` — árvore não vazia):**  
  Começamos aplicando `simpl in H1.` e `destruct H1 as [Hy [Hl Hr]].` para separar a hipótese de que todos os nós de `t` satisfazem `P` em três sub-hipóteses: `Hy : P y' v'` (nó central), `Hl : ForallT P l'` (subárvore esquerda) e `Hr : ForallT P r'` (subárvore direita). Também temos as duas hipóteses de indução: `IHl : ForallT P l' -> ForallT P (insert k v l')` e `IHr : ForallT P r' -> ForallT P (insert k v r')`.

  Ao rodar `simpl.`, `insert k v (T l' y' v' r')` se expande para uma árvore condicional (`if k <? y' ... else if k >? y' ...`), lembrando que `k <? y'` pode aparecer na tela como `y' >? k` por conta da notação do arquivo. Enquanto houver um `if` no objetivo, o Coq não consegue expandir `ForallT` nem enxergar as subárvores isoladas; por isso, precisamos abrir cada teste booleano com `destruct`, sempre posicionando os bullets (`+`, `*`, `--`) *depois* do `destruct` para que cada ramo fique em seu próprio bloco e tomando cuidado para testar sempre com a chave `y'` (e nunca com o valor `v'`):

  1. **Subcaso `k < y'` (`destruct (k <? y')` resulta em `true` — inserção à esquerda):**  
     A árvore resultante é `T (insert k v l') y' v' r'`. Após `simpl. repeat split.`, a conjunção é quebrada em três metas:
     - `P y' v'` (a raiz não mudou): fechada por `exact Hy.`;
     - `ForallT P (insert k v l')`: aplicamos `apply IHl.`, que lê a implicação `ForallT P l' -> ForallT P (insert k v l')` de trás para frente e pede apenas `ForallT P l'`, fechado por `exact Hl.`;
     - `ForallT P r'` (a subárvore direita não mudou): fechada por `exact Hr.`.
  2. **Subcaso `k > y'` (`k <? y'` é `false` e `destruct (k >? y')` resulta em `true` — inserção à direita):**  
     A árvore resultante é `T l' y' v' (insert k v r')`. Novamente, `simpl. repeat split.` abre as três condições (exatamente o que `auto.` faria automaticamente):
     - `P y' v'` fecha com `exact Hy.`;
     - `ForallT P l'` fecha com `exact Hl.`;
     - `ForallT P (insert k v r')` fecha com `apply IHr. exact Hr.`.
  3. **Subcaso `k = y'` (`k <? y'` é `false` e `k >? y'` é `false` — substituição na raiz):**  
     Como a chave já estava na raiz, o par `(y', v')` é substituído por `(k, v)`, gerando `T l' k v r'`. Após `simpl. repeat split.`, a nova raiz satisfaz `P` por `exact H2.`, enquanto esquerda e direita permanecem válidas por `exact Hl.` e `exact Hr.`.

### Código em `bst.v` (linhas 260–298)

```coq
Lemma ForallT_insert : forall (V : Type) (P : key -> V -> Prop) (t : tree V),
    ForallT P t -> forall (k : key) (v : V),
      P k v -> ForallT P (insert k v t).

Proof.
  (* Em que V é o tipo da árvore de busca, P a propriedade qualquer, t a árvore em questão, H1 a hipótese  *)
  (* de que todos os nós de t satisfazem a propriedade P, k é a chave e v é o valor
   e H2 é a hipótese de que a chave k e o valor v satisfazem a propriedade P *)
  intros V P t H1. intros k v H2.
  (* Indução em t assumindo a árvore de busca como hipótese para cada caso: l' y' v' r' H' são apenas 
  variáveis para representar os parâmetros passados para o construtor de árvore.  *)
  induction t as [| l' IHl y' v' r' IHr].
  (* Caso 1: árvore vazia *)
   - simpl. auto. 
   (* Caso 2: árvore não vazia, se destrincha em 3 casos: k maior, menor ou igual *) 
   - simpl in H1. 
   (*Separa a hipótese de que todos os nós satisfazem a propriedade P em três subhipóteses:
    P satisfaz o nó central, P satisfaz os nós da subárvore esquerda e P satisfaz os nós da subárvore direita 
   *) 
     destruct H1 as [Hy [Hl Hr]]. simpl.
         destruct (k <? y').
     + (* Caso 2.1: k < y' (insere na esquerda) *)
       simpl. repeat split.
       * exact Hy.
       * apply IHl. exact Hl.
       * exact Hr.
     + (* Caso 2.2: k >= y' *)
       destruct (k >? y').
       * (* Caso 2.2a: k > y' (insere na direita) *)
         simpl. repeat split.
         -- exact Hy.
         -- exact Hl.
         -- apply IHr. exact Hr.
       * (* Caso 2.2b: k = y' (substitui na raiz) *)
         simpl. repeat split.
         -- exact H2.
         -- exact Hl.
         -- exact Hr.
Qed.
```

---

## Questão 3 — `insert_BST`

**Enunciado (`bst.v`, linhas 304–305):**  
Provar que, ao receber uma árvore binária de busca `t`, a função `insert k v t` produz outra árvore binária de busca.

### Explicação lógica

Introduzimos `V`, `k`, `v`, `t` e a hipótese `H : BST t`, e seguimos por **indução estrutural em `t`**.

- **Caso Base (`t = E` — árvore vazia):**  
  `insert k v E` resulta em `T E k v E`. Aplicando `apply BST_T.` (e quebrando com `repeat split.`), precisamos provar duas propriedades `ForallT` sobre subárvores vazias `E` (reduzidas a `True` por `simpl. auto.`) e que ambas as subárvores vazias são BSTs (`exact BST_E.`).

- **Passo Indutivo (`t = T l' y' v' r'` — árvore preenchida):**  
  Diferente de `ForallT` (que é uma função aberta com `simpl`), `BST` é um predicado `Inductive`. Por isso, precisamos usar **`inv H.`** para decompor `BST (T l' y' v' r')` nas suas 4 premissas: todas as chaves de `l'` são `< y'`, todas de `r'` são `> y'`, `BST l'` e `BST r'`. *(Observação prática: quando `inv H.` é chamado antes do primeiro `bdestruct`, essas hipóteses ficam abertas uma única vez para todos os ramos; quando chamado depois do primeiro `bdestruct`, como na escrita abaixo, é necessário repetir `inv H.` dentro dos ramos seguintes.)*

  Além disso, `insert` testa primeiro `k <? y'` e depois `k >? y'`. Aqui não podemos usar um `destruct` comum nos booleanos, porque precisamos preservar no contexto as desigualdades aritméticas (`k < y'`, `y' < k`, `y' <= k`, `k <= y'`) para provar o invariante de BST. Por isso usamos **`bdestruct`**:

  1. **Subcaso `k < y'` (`bdestruct (k <? y')` = `true` — inserção à esquerda):**  
     Objetivo: `BST (T (insert k v l') y' v' r')`. Aplicamos `BST_T`:
     - todas as chaves de `insert k v l'` são `< y'`: aplicamos o lema **`ForallT_insert` (Questão 2)**, usando a propriedade de `l'` e a hipótese `H0 : k < y'` vinda do `bdestruct`;
     - todas as chaves de `r'` são `> y'`: já estava no contexto (`auto.`);
     - `BST (insert k v l')`: vale pela hipótese de indução `IHl` aplicada a `BST l'` (`H7`);
     - `BST r'`: já estava no contexto (`H8`).
  2. **Subcaso `k > y'` (`bdestruct (k >? y')` = `true` — inserção à direita):**  
     Simétrico ao anterior: aplicamos `BST_T`, usamos **`ForallT_insert`** para mostrar que todas as chaves de `insert k v r'` continuam `> y'` (com `y' < k` que vale como `k > y'`), e aplicamos `IHr` sobre `BST r'` (`H9`).
  3. **Subcaso `k = y'` (substituição na raiz):**  
     A árvore vira `T l' k v r'`. Ao aplicar `BST_T`, surge uma diferença sutil de nomes: o objetivo pede `ForallT (fun y _ => y < k) l'` e `ForallT (fun y _ => y > k) r'`, mas nossas hipóteses `H6` e `H7` falam da chave antiga `y'`. Como os dois `bdestruct` deixaram `H0 : y' <= k` e `H1 : k <= y'` no contexto, temos exatamente `k = y'`. Usando **`replace k with y' by lia.`** (ou `assert (Heq : k = y') by lia. subst.` antes de `apply BST_T.`), substituímos `k` por `y'` e fechamos as 4 metas com `H6`, `H7`, `H8` e `H9`.

### Código em `bst.v` (linhas 304–335)

```coq
Theorem insert_BST : forall (V : Type) (k : key) (v : V) (t : tree V),
    BST t -> BST (insert k v t).
Proof.
  intros V k v t H. induction t as [| l' IHl y' v' r' IHr].
  (*Caso árvore vazia*)
  - simpl. apply BST_T. repeat split.
    + simpl. auto.
    + exact BST_E.
    + exact BST_E.
  (* Caso árvore preenchida  *)
  - simpl.
    bdestruct (k <? y'). inv H.
    + apply BST_T.
      * apply ForallT_insert.
        ** auto.
        ** exact H0.
      * auto.
      * apply IHl. exact H7.
      * exact H8.
    + bdestruct (k >? y'). apply BST_T. inv H.
      * auto.
      * apply ForallT_insert. inv H.
        ** auto.
        ** auto.
      * inv H. exact H8.
      * inv H. apply IHr. exact H9.
      * inv H. apply BST_T.
        ** replace k with y' by lia. exact H6.
        ** replace k with y' by lia. exact H7.
        ** exact H8.
        ** exact H9.
Qed.
```

---

## Questão 4 — `lookup_insert_neq`

**Enunciado (`bst.v`, linhas 390–392):**  
Provar que, se `k <> k'`, buscar `k'` em `insert k v t` com `lookup` produz o mesmo resultado que buscar `k'` em `t`.

### Explicação lógica

Essa propriedade vale para **qualquer** árvore `t` (nem exige `BST t`), porque `insert` e `lookup` seguem exatamente os mesmos desvios de comparação ao caminhar pela árvore. Fazemos **indução em `t`** e deixamos a tática `bdall` automatizar os testes booleanos, contradições via `lia` e hipóteses de indução.

- **Caso Base (`t = E` — árvore vazia):**  
  `insert k v E` cria `T E k v E`. Como sabemos por hipótese que `k <> k'`, ao executar `lookup d k' (T E k v E)` a chave `k'` nunca coincide com `k` (o ramo `k' = k` é descartado por `lia`), descendo para `E` e retornando `d` — o mesmo valor retornado por `lookup d k' E`.

- **Passo Indutivo (`t = T t1 y v' t2` — árvore não vazia):**  
  `bdall` abre os `if`s de `insert` (comparando `k` com `y`) e de `lookup` (comparando `k'` com `y`):
  - se `k` foi inserida de um lado e `k'` é buscada no outro, a subárvore consultada por `lookup` não foi modificada (igualdade trivial);
  - se `k` e `k'` descem para o **mesmo lado** (`t1` ou `t2`), aplica-se a hipótese de indução correspondente;
  - se `k = y` (inserção substitui apenas o valor da raiz), como `k <> k'`, sabemos que `k' <> y`, então `lookup` ignora a raiz alterada e desce normalmente para `t1` ou `t2`.

### Código em `bst.v` (linhas 390–397)

```coq
Theorem lookup_insert_neq :
  forall (V : Type) (t : tree V) (d : V) (k k' : key) (v : V),
   k <> k' -> lookup d k' (insert k v t) = lookup d k' t.
Proof.
  intros V t d k k' v H. induction t.
  - bdall.
  - bdall.
Qed.
```

---

## Questão 5 — `bound_default`

**Enunciado (`bst.v`, linhas 406–409):**  
Provar que, se `bound k t = false`, então `lookup d k t = d`.

### Explicação lógica

Como tanto `bound` quanto `lookup` percorrem `t` pelas mesmas comparações booleanas, fazemos **indução estrutural em `t`**.

- **Caso Base (`t = E` — árvore vazia):**  
  `lookup d k E` reduz para `d`. Logo o objetivo fica `d = d`, fechado por `simpl. reflexivity.`.

- **Passo Indutivo (`t = T t1 k0 v t2` — árvore não vazia):**  
  Um detalhe crucial antes de abrir os `if`s é usar **`simpl in *.`** em vez de apenas `simpl.`. Se usarmos apenas `simpl.`, somente o objetivo (`lookup`) é reduzido; a hipótese `H : bound k (T t1 k0 v t2) = false` fica sem expandir e, ao abrir o teste booleano com `bdestruct` (que só substitui no objetivo, não nas hipóteses), `H` permaneceria presa na forma `(if k0 >? k then bound k t1 else ...) = false`. Usando `simpl in *.`, tanto `lookup` quanto `bound` são simplificados juntos.

  Outro ponto importante é que aqui **não precisamos das desigualdades numéricas** (`<`, `>`, `<=`) para `lia`: basta abrir os testes booleanos com `destruct` (que substitui o valor booleano simultaneamente no objetivo e em `H`). Na prova abaixo, o primeiro ramo foi aberto com `bdestruct (k0 >? k).` após `simpl in *.` e o segundo ramo usou `simpl. destruct (k >? k0).`:

  1. **Subcaso `k < k0` (`k0 >? k = true`):**  
     `bound` e `lookup` descem para a esquerda (`t1`). Assim, `H` se reduz a `bound k t1 = false` e o objetivo vira `lookup d k t1 = d`. Não aplicamos `H` diretamente no objetivo, e sim a **hipótese de indução `IHt1`** (que afirma `bound k t1 = false -> lookup d k t1 = d`), fechando com `apply IHt1. exact H.`.
  2. **Subcaso `k > k0` (`k0 >? k = false` e `k >? k0 = true`):**  
     `bound` e `lookup` descem para a direita (`t2`). De forma simétrica, fechamos com `apply IHt2. exact H.`.
  3. **Subcaso `k = k0` (`k0 >? k = false` e `k >? k0 = false`):**  
     Quando `k = k0`, a busca encontra a chave exatamente na raiz, então `bound k (T t1 k0 v t2)` avalia para `true`. Com isso, a hipótese `H` se transforma em **`true = false`**, uma impossibilidade lógica entre construtores distintos de `bool`. A tática **`discriminate.`** detecta essa contradição e encerra o ramo imediatamente.

### Código em `bst.v` (linhas 406–418)

```coq
Theorem bound_default :
  forall (V : Type) (k : key) (d : V) (t : tree V),
    bound k t = false ->
    lookup d k t = d.
Proof.
  intros V k d t H. induction t.
  - simpl. reflexivity.
  - simpl in *. bdestruct (k0 >? k).
    + apply IHt1. exact H.
    + simpl. destruct (k >? k0).
      * apply IHt2. exact H.  
      * discriminate.
Qed.
```

---

## Questão 6 — `ForallT_remove_min`

**Enunciado (`bst.v`, linhas 492–496):**  
Provar que, se todos os nós de `T l k v r` satisfazem `P` e `remove_min l k v r = (m, w, t')`, então o par removido `(m, w)` e todos os nós da árvore resultante `t'` também satisfazem `P`.

### Explicação lógica

Antes de começar a indução, há uma regra fundamental de **generalização**: `remove_min l k v r` faz recursão exclusivamente sobre a subárvore esquerda **`l`**, mas na chamada recursiva `remove_min ll lk lv lr` todos os demais argumentos (`r`, `t'`, `k`, `m`, `v`, `w`) mudam de valor (passam a ser `lr`, `t`, `lk`, `m'`, `lv`, `w'`). Se fizéssemos `intros` de todas as variáveis antes do `induction l`, a hipótese de indução `IHll` ficaria "congelada" esperando os valores originais `k`, `v`, `r` e `T t k v r`, impossibilitando aplicá-la à chamada recursiva sobre `ll lk lv lr`. Por isso, introduzimos apenas `intros V P l.`, aplicamos `induction l as [| ll IHll lk lv lr IHlr]`, e **só então** executamos `; intros r t' k m' v w' H1 H2.`. Assim `IHll` permanece quantificada com `forall` para quaisquer parâmetros.

- **Caso Base (`l = E` — subárvore esquerda vazia):**  
  Quando `l` é vazia, `remove_min E k v r` devolve `(k, v, r)`. Este é o **único caso** em que o par removido `(m', w')` coincide com a raiz `(k, v)`. Aplicando `simpl in *.` e `inv H2.`, o Coq decompõe a igualdade de triplas `(k, v, r) = (m', w', t')`, substituindo `m'` por `k`, `w'` por `v` e `t'` por `r`. Em seguida, `destruct H1` separa `P k v` e `ForallT P r` (já que `ForallT P E` é `True`), e `split` fecha as duas metas com `exact H.` e `apply H0.`.

- **Passo Indutivo (`l = T ll lk lv lr` — subárvore esquerda não vazia):**  
  Quando `l` não é vazia, `(m', w')` **não** é `(k, v)` — ele vem da busca recursiva na subárvore esquerda. Fazemos:
  1. `simpl in *.` e `destruct H1 as [h1 [h2 h3]].`, separando `h1 : P k v` (raiz), `h2 : P lk lv /\ ForallT P ll /\ ForallT P lr` (que é definicionalmente igual a `ForallT P (T ll lk lv lr)`) e `h3 : ForallT P r` (subárvore direita).
  2. `destruct (remove_min ll lk lv lr) as [[m w] t] eqn:Hrm.`, seguindo a dica do enunciado para dar nome ao resultado recursivo e guardar a equação `Hrm : remove_min ll lk lv lr = (m, w, t)`. (Não usamos `inv Hrm.` aqui porque `remove_min` é uma função `Fixpoint`, e não um construtor indutivo.)
  3. `inv H2.` unpacka `(m, w, T t k v r) = (m', w', t')`, igualando `m = m'`, `w = w'` e `t' = T t k v r`.
  4. Executamos **`destruct (IHll lr t lk m' lv w' h2 Hrm) as [Hm Ht].`**. No Coq (pelo princípio de Curry-Howard), uma hipótese quantificada com `forall` e `->` funciona como uma **função de prova**: `IHll` recebe 8 argumentos — os 6 dados da subárvore esquerda (`lr`, `t`, `lk`, `m'`, `lv`, `w'`) mais as 2 provas das premissas (`h2` e `Hrm`) — e devolve uma prova da conjunção `P m' w' /\ ForallT P t`. O `destruct ... as [Hm Ht]` já quebra essa conjunção imediatamente em `Hm : P m' w'` e `Ht : ForallT P t` (o mesmo que fazer `specialize` seguido de `destruct`, porém mantendo `IHll` intacta).
  5. Por fim, `simpl. repeat split.` abre `P m' w' /\ ForallT P (T t k v r)`, e fechamos com `Hm`, `h1`, `Ht` e `h3`.

### Código em `bst.v` (linhas 492–509)

```coq
Lemma ForallT_remove_min :
  forall (V : Type) (P : key -> V -> Prop) (l r t' : tree V) (k m : key) (v w : V),
    ForallT P (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    P m w /\ ForallT P t'.
Proof.
  intros V P l.
  induction l as [| ll IHll lk lv lr IHlr]; intros r t' k m' v w' H1 H2.
  - simpl in *. inv H2. destruct H1. split.
    + exact H. 
    + apply H0.
  - simpl in *. destruct H1 as [h1 [h2 h3]]. destruct (remove_min ll lk lv lr) as [[m w] t] eqn:Hrm.
    inv H2. destruct (IHll lr t lk m' lv w' h2 Hrm) as [Hm Ht]. simpl. repeat split.
    + apply Hm.
    + exact h1.
    + exact Ht.
    + exact h3.
Qed.
```

---

## Questão 7 — `remove_min_BST`

**Enunciado (`bst.v`, linhas 516–520):**  
Provar que, se `T l k v r` é uma BST e `remove_min l k v r = (m, w, t')`, então a árvore resultante `t'` continua sendo uma BST e todas as suas chaves são estritamente maiores que a chave removida `m`.

### Explicação lógica

A regra prática para escolher sobre o que induzir é olhar onde a função faz casamento de padrão (`match`): em `remove_min l k v r`, o `match` ocorre sobre **`l`**, e não sobre a árvore de saída `t'` (induzir em `t'` não destravaria a definição de `remove_min`). Além disso, assim como na Questão 6, mantemos `r, t', k, m, v, w` quantificados e **não** quebramos o `/\` da conclusão antes do `induction l`, para que a hipótese de indução `IHll` entregue **as duas conclusões juntas** (`BST t` e `ForallT (fun y _ => y > m) t`).

*(Um detalhe sintático do comando `intros ... . repeat split.` na primeira linha da prova: como o `.` encerra a sentença antes do `repeat split.`, esse `repeat split.` atua apenas na primeira meta aberta — o caso base — dividindo-o em dois bullets `-`, enquanto o passo indutivo fica como terceiro bullet `-` ainda com o `/\` intacto.)*

- **Caso Base (`l = E` — subárvore esquerda vazia):**  
  - 1º bullet (`BST t'`): `simpl in *. inv H2.` substitui `m = k`, `w = v`, `t' = r`. `inv H1.` extrai de `BST (T E k v r)` a hipótese `H7 : BST r`, fechando o objetivo com `exact H7.`.
  - 2º bullet (`ForallT (fun y _ => y > m) t'`): após `inv H2. inv H1.`, a hipótese `H5 : ForallT (fun y _ => y > k) r` coincide exatamente com o objetivo (`exact H5.`).

- **Passo Indutivo (`l = T ll lk lv lr` — subárvore esquerda não vazia):**  
  1. Abrimos `destruct (remove_min ll lk lv lr) as [[m' w'] t] eqn:Hrm.`, depois `inv H1.` e `inv H2.`. Com isso:
     - `t'` passa a ser `T t k v r` (e `m' = m`, `w' = w`);
     - de `BST (T (T ll lk lv lr) k v r)`, temos `H5 : ForallT (fun y _ => y < k) (T ll lk lv lr)`, `H6 : ForallT (fun y _ => y > k) r`, `H7 : BST (T ll lk lv lr)` e `H8 : BST r`.
     *(Atenção importante: não aplicamos outro `simpl in *.` após `inv H1.`, pois isso abriria `H5` em conjunções e impediria o Coq de inferir o predicado `P` automaticamente por `_` na chamada de `ForallT_remove_min` logo abaixo.)*
  2. Aplicamos a hipótese de indução **`destruct (IHll lr t lk m lv w H7 Hrm) as [Hbst Hgt].`**, tomando cuidado para passar **`lr`** (a subárvore direita de `T ll lk lv lr`, e não `r`) e **`H7`** (a prova de `BST (T ll lk lv lr)`, e não `H5`). Isso nos dá `Hbst : BST t` e `Hgt : ForallT (fun y _ => y > m) t`.
  3. Aplicamos o lema da **Questão 6 (`ForallT_remove_min`)** sobre `H5` e `Hrm`: como todos os nós de `T ll lk lv lr` eram `< k`, concluímos que a chave mínima removida satisfaz **`Hm : m < k`** e que o restante da subárvore esquerda continua menor que `k` (`Ht : ForallT (fun y _ => y < k) t`).
  4. Agora fazemos `split.` para provar as duas partes da conclusão:
     - **1ª parte (`BST (T t k v r)`):** fechada por `auto.`, que invoca `BST_T` usando `Ht`, `H6`, `Hbst` e `H8`.
     - **2ª parte (`ForallT (fun y _ => y > m) (T t k v r)`):** após `simpl. repeat split.`, precisamos de 3 fatos:
       - `k > m`: vale diretamente por `exact Hm.` (`m < k`);
       - `ForallT (fun y _ => y > m) t`: vale por `exact Hgt.`;
       - `ForallT (fun y _ => y > m) r`: sabemos por `H6` que toda chave `y` em `r` é `> k`, e por `Hm` que `m < k`. Pela **transitividade** (`y > k` e `m < k` implicam `y > m`), aplicamos o lema **`ForallT_impl`** passando explicitamente `P := (fun y _ => y > k)` e `Q := (fun y _ => y > m)` sobre `r`: provamos a implicação ponto a ponto com `intros. lia.` e entregamos `exact H6.`.

### Código em `bst.v` (linhas 516–536)

```coq
Lemma remove_min_BST :
  forall (V : Type) (l r t' : tree V) (k m : key) (v w : V),
    BST (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    BST t' /\ ForallT (fun y _ => y > m) t'.
Proof.
  intros V l. induction l as [| ll IHll lk lv lr IHlr]; intros r t' k m v w H1 H2. repeat split.
  - simpl in *. inv H2. inv H1. exact H7.
  - simpl in *. inv H2. inv H1. exact H5.
  - simpl in *. destruct (remove_min ll lk lv lr) as [[m' w'] t] eqn:Hrm. inv H1. inv H2.
      destruct (IHll lr t lk m lv w H7 Hrm) as [Hbst Hgt].
      destruct (ForallT_remove_min _ _ _ _ _ _ _ _ _ H5 Hrm) as [Hm Ht].
      split.
      + auto.
      + simpl. repeat split.
        * exact Hm.
        * exact Hgt.
        * apply (ForallT_impl V (fun y _ => y > k) (fun y _ => y > m) r).
          -- intros. lia.
          -- exact H6.
Qed.
```

---

## Questão 8 — `ForallT_delete`

**Enunciado (`bst.v`, linhas 542–543):**  
Provar que, se todos os nós de `t` satisfazem uma propriedade `P`, então todos os nós que permanecem em `delete k t` também satisfazem `P`.

### Explicação lógica

Intuitivamente, remover uma chave de uma árvore nunca cria elementos novos — ou mantém os nós originais, ou promove o menor elemento da subárvore direita para a raiz. Como `k` e `P` não mudam nas chamadas recursivas de `delete`, fazemos `intros.` e **indução estrutural em `t`**.

- **Caso Base (`t = E` — árvore vazia):**  
  `delete k E` é `E`, e `ForallT P E` reduz para `True` (`simpl. auto.`).

- **Passo Indutivo (`t = T t1 k0 v t2` — árvore não vazia):**  
  Usamos `simpl. bdall.` para quebrar os 3 casos de comparação entre `k` e a chave da raiz `k0`:
  1. **Subcaso `k < k0` (`delete` atua à esquerda — `T (delete k t1) k0 v t2`):**  
     Abrimos `H` (`inv H. inv H2.`, extraindo `H1 : P k0 v`, `H : ForallT P t1` e `H3 : ForallT P t2`). Com `simpl. repeat split.`, a raiz vale por `H1`, a subárvore esquerda vale pela hipótese de indução `IHt1` aplicada a `H`, e a subárvore direita vale por `H3`.
  2. **Subcaso `k > k0` (`delete` atua à direita — `T t1 k0 v (delete k t2)`):**  
     De forma simétrica, extraímos a raiz, `t1` e `t2` de `H` (`inv H. destruct H3.`), mantendo a raiz e `t1` e aplicando `IHt2` em `t2`.
  3. **Subcaso `k = k0` (remoção da raiz):**  
     O objetivo fica parado em `ForallT P (match t2 with | E => t1 | T rl rk rv rr => ... end)`. Primeiro desestruturamos `H` com `simpl in *. destruct H as [h1 [h2 h3]].` (onde `h2 : ForallT P t1` e `h3 : ForallT P t2`). Para abrir o `match` sobre a subárvore direita, fazemos análise de casos com **`destruct t2 as [| rl rk rv rr].`** (aqui basta `destruct`, sem precisar de indução em `t2`, pois o lema `ForallT_remove_min` já resolve o comportamento de `remove_min`):
     - **Se `t2 = E` (direita vazia):** a árvore resultante é simplesmente `t1`, que satisfaz `P` por `exact h2.`.
     - **Se `t2 = T rl rk rv rr` (direita não vazia):** o `destruct t2` atualiza `h3` para `ForallT P (T rl rk rv rr)`. Abrimos a chamada recursiva com `destruct (remove_min rl rk rv rr) as [[m w] t'] eqn:Hrm.` e aplicamos **`ForallT_remove_min` (Questão 6)** em `h3` e `Hrm`, obtendo `Hm : P m w` (o novo nó da raiz satisfaz `P`) e `Ht : ForallT P t'` (o restante da subárvore direita satisfaz `P`). Junto com `h2 : ForallT P t1`, fechamos `ForallT P (T t1 m w t')`.

### Código em `bst.v` (linhas 542–564)

```coq
Lemma ForallT_delete : forall (V : Type) (P : key -> V -> Prop) (k : key) (t : tree V),
    ForallT P t -> ForallT P (delete k t).
Proof.
intros. induction t.
 - simpl. auto.
 - simpl. bdall. inv H. inv H2.
  + simpl. repeat split.
   * exact H1.
   * apply IHt1. exact H.
   * exact H3.
  + simpl. inv H. destruct H3. repeat split. 
   * exact H2.
   * exact H.
   * apply IHt2. exact H3.
  + simpl in *. destruct H as [h1 [h2 h3]]. destruct t2 as [| rl rk rv rr].
   * exact h2.
   * destruct (remove_min rl rk rv rr) as [[m w] t'] eqn:Hrm.
     destruct (ForallT_remove_min _ _ _ _ _ _ _ _ _ h3 Hrm) as [Hm Ht].
     simpl. repeat split.
     ** exact Hm.
     ** exact h2.
     ** exact Ht.
Qed.
```

---

## Questão 9 — `delete_BST`

**Enunciado (`bst.v`, linhas 570–571):**  
Provar que, ao receber uma árvore binária de busca `t`, a função `delete k t` produz uma árvore binária de busca.

### Explicação lógica

Introduzimos `V`, `k`, `t` e `H : BST t`, e aplicamos **indução estrutural em `t`**.

- **Caso Base (`t = E` — árvore vazia):**  
  `delete k E` retorna `E`, que satisfaz `BST E` por `BST_E` (`auto.`).

- **Passo Indutivo (`t = T t1 k0 v t2` — árvore não vazia):**  
  `simpl. bdall.` divide a função `delete` nos 3 casos de busca. *(Como `inv H.` foi colocado depois de `bdall.`, ele abre `H` no primeiro ramo e precisa ser repetido nos dois seguintes; colocando `inv H.` antes de `bdall.`, `H` já fica aberto para todos os ramos de uma só vez.)*

  1. **Subcaso `k < k0` (`BST (T (delete k t1) k0 v t2)`):**  
     Aqui não é necessário desestruturar nenhuma subárvore — aplicamos diretamente `apply BST_T.` e ligamos as peças já provadas:
     - todas as chaves de `delete k t1` são `< k0`: aplicamos **`ForallT_delete` (Questão 8)** sobre `H5` (`ForallT (fun y _ => y < k0) t1`);
     - todas as chaves de `t2` são `> k0`: já vale por `exact H6.`;
     - `BST (delete k t1)`: vale pela hipótese de indução `IHt1` aplicada a `H7`;
     - `BST t2`: já vale por `exact H8.`.
  2. **Subcaso `k > k0` (`BST (T t1 k0 v (delete k t2))`):**  
     Simétrico ao anterior: após `inv H. apply BST_T.`, mantemos `t1` (`H6` e `H8`), aplicamos **`ForallT_delete`** em `H7` para mostrar que tudo que sobra em `delete k t2` continua `> k0`, e usamos `IHt2` em `H9`.
  3. **Subcaso `k = k0` (remoção da raiz):**  
     Abrimos a subárvore direita com `destruct t2 as [| rl rk rv rr].`:
     - **Se `t2 = E` (direita vazia):** a árvore resultante é `t1`, que já é uma BST após `inv H.` (`exact H8.`).
     - **Se `t2 = T rl rk rv rr` (direita não vazia):** a raiz `k0` é substituída pelo menor elemento `(m, w)` da direita, gerando `T t1 m w t'`. Após abrir `destruct (remove_min rl rk rv rr) as [[m w] t'] eqn:Hrm. inv H.`, juntamos todos os teoremas anteriores do arquivo:
       - **`remove_min_BST` (Questão 7)** em `H9` e `Hrm`: garante que `t'` continua sendo BST (`H : BST t'`) e que todas as chaves restantes de `t'` são maiores que a nova raiz `m` (`H2 : ForallT (fun y _ => y > m) t'`);
       - **`ForallT_remove_min` (Questão 6)** em `H7` e `Hrm`: como todos os nós originais da subárvore direita eram `> k0`, o mínimo `m` retirado dela também satisfaz `H3 : m > k0`;
       - **Aplicando `BST_T` em `T t1 m w t'`:** para provar que todas as chaves de `t1` são menores que a nova raiz `m`, usamos **`ForallT_impl`** combinando `H6 : ForallT (fun y _ => y < k0) t1` com `H3 : m > k0` (`y < k0` e `k0 < m` implicam `y < m`). É importante passar a chave da raiz original **`k0`** (e não `k`) como predicado de partida `fun y _ => y < k0` em `ForallT_impl`, para que a segunda submeta case diretamente com `exact H6.` sem exigir substituição adicional. Fechamos a implicação com `intros. lia.`, a premissa com `exact H6.`, e os outros três requisitos de `BST_T` com `exact H2.`, `exact H8.` e `exact H.`.

### Código em `bst.v` (linhas 570–598)

```coq
Theorem delete_BST : forall (V : Type) (k : key) (t : tree V),
    BST t -> BST (delete k t).
Proof.
  intros. induction t.
  - auto.
  - simpl. bdall. inv H.
    + apply BST_T.
      * apply ForallT_delete. exact H5.
      * exact H6.
      * apply IHt1. exact H7.
      * exact H8.
    + inv H. apply BST_T.
      * exact H6.
      * apply ForallT_delete. exact H7.
      * exact H8.
      * apply IHt2. exact H9.
    + destruct t2 as [| rl rk rv rr].
     * inv H. exact H8.
     * destruct (remove_min rl rk rv rr) as [[m w] t'] eqn:Hrm. inv H.
       destruct (remove_min_BST _ _ _ _ _ _ _ _ H9 Hrm).
       destruct (ForallT_remove_min _ _ _ _ _ _ _ _ _ H7 Hrm).
      apply BST_T.
      ** apply (ForallT_impl V (fun y _ => y < k0) (fun y _ => y < m) t1).
      *** intros. lia.
      *** exact H6.
      ** exact H2.
      ** exact H8.
      ** exact H.
Qed.
```
