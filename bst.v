(* begin hide *)
From Stdlib Require Import String Arith Lia List.
Import ListNotations.

Notation  "a >=? b" := (Nat.leb b a) (at level 70) : nat_scope.
Notation  "a >? b"  := (Nat.ltb b a) (at level 70) : nat_scope.
(* end hide *)

(** ** Árvores binárias *)

(** Utilizaremos números naturais para representar as chaves dos nós de
    nossas árvores binárias de busca, pois os naturais possuem uma ordem
    total, decidida pela função [<=?], sobre a qual a biblioteca padrão já
    dispõe de diversos teoremas. *)

Definition key := nat.

(** Além disso, os nós armazenarão pares chave/valor, em que o valor
    associado a uma chave tem um tipo [V] qualquer. Definimos indutivamente o
    tipo [tree] para representar árvores binárias cujos nós contêm uma chave
    [k] e um valor [v]. O tipo [tree] possui dois construtores: [E], que
    representa a árvore vazia, e [T], que recebe os seguintes argumentos:

    - [l]: a subárvore à esquerda do nó atual;
    - [k]: a chave do nó atual;
    - [v]: o valor associado à chave [k];
    - [r]: a subárvore à direita do nó atual.

    Nesta construção, cada chave está associada a um único valor. *)

Inductive tree (V : Type) : Type :=
| E
| T (l : tree V) (k : key) (v : V) (r : tree V).

(* begin hide *)
Arguments E {V}.
Arguments T {V}.
(* end hide *)

(** Por exemplo, a árvore binária com valores do tipo [string]
<<
      4 -> "four"
      /        \
     /          \
  2 -> "two"   5 -> "five"
>>
    é representada da seguinte forma: *)

Definition ex_tree : tree string :=
  (T (T E 2 "two" E) 4 "four" (T E 5 "five" E))%string.

(** A árvore vazia [empty_tree] não contém chaves: *)

Definition empty_tree {V : Type} : tree V := E.

(** ** Busca *)

(** Uma árvore binária de busca é caracterizada pelo seguinte invariante:
    dado qualquer nó não vazio com chave [k], todas as chaves da subárvore à
    esquerda são menores do que [k], e todas as chaves da subárvore à direita
    são maiores do que [k].

    Nossa primeira tarefa será formalizar esse invariante. Para isso,
    utilizaremos a função [ForallT]: *)

Fixpoint ForallT {V : Type} (P: key -> V -> Prop) (t: tree V) : Prop :=
  match t with
  | E => True
  | T l k v r => P k v /\ ForallT P l /\ ForallT P r
  end.

(** A proposição [ForallT P t] afirma que todos os nós de [t] satisfazem a
    propriedade [P]. Se a árvore é vazia, a propriedade é satisfeita por
    vacuidade, e por isso [ForallT] retorna [True]. Se a árvore não é vazia,
    isto é, se tem a forma [T l k v r], então o nó com chave [k] e valor [v]
    deve satisfazer [P], assim como todos os nós das subárvores à esquerda e
    à direita.

    O invariante das árvores binárias de busca, chamado [BST], é definido
    indutivamente por dois construtores:

    - [BST_E] é um axioma que estabelece que a árvore vazia é uma árvore
      binária de busca;

    - [BST_T] é a regra segundo a qual uma árvore não vazia [T l x v r] é uma
      árvore binária de busca quando todas as chaves da subárvore à esquerda
      são menores do que [x], todas as chaves da subárvore à direita são
      maiores do que [x], e ambas as subárvores são também árvores binárias
      de busca: *)

Inductive BST {V : Type} : tree V -> Prop :=
| BST_E : BST E
| BST_T : forall l x v r,
    ForallT (fun y _ => y < x) l ->
    ForallT (fun y _ => y > x) r ->
    BST l ->
    BST r ->
    BST (T l x v r).

(* begin hide *)
#[export] Hint Constructors BST : core.
Ltac inv H := inversion H; clear H; subst.
(* end hide *)

(** A primeira operação fundamental das árvores binárias de busca é a
    busca, que pode ser implementada de forma muito eficiente. A função
    [bound k t] retorna [true] quando [k] é uma chave de [t], e [false] caso
    contrário. *)

Fixpoint bound {V : Type} (x : key) (t : tree V) :=
  match t with
  | E => false
  | T l y v r => if x <? y then bound x l
                else if x >? y then bound x r
                     else true
  end.

(** Analogamente, a função [lookup d k t] retorna o valor associado à chave
    [k] em [t], ou o valor %\emph{default}% [d] quando [k] não é uma chave de
    [t]. *)

Fixpoint lookup {V : Type} (d : V) (x : key) (t : tree V) : V :=
  match t with
  | E => d
  | T l y v r => if x <? y then lookup d x l
                else if x >? y then lookup d x r
                     else v
  end.

(** Observe que, se [t] não for uma árvore binária de busca, as funções
    [bound] e [lookup] podem retornar respostas erradas: *)

Module NotBst.
  Open Scope string_scope.

  (** De fato, considere a seguinte árvore, que não é uma árvore binária de
      busca: *)

  Definition t : tree string :=
    T (T E 5 "five" E) 4 "four" (T E 2 "two" E).

  (** Ela contém a chave [2], mas em uma posição em que as funções [bound] e
      [lookup] não a procuram: *)

  Example not_bst_bound_wrong :
    bound 2 t = false.
  Proof.
    reflexivity.
  Qed.

  Example not_bst_lookup_wrong :
    lookup "" 2 t <> "two".
  Proof.
    simpl. unfold not. intros contra. discriminate.
  Qed.
End NotBst.

(** ** Inserção *)

(** A segunda operação fundamental das árvores binárias de busca que
    estudaremos neste projeto é a inserção. A função [insert k v t] insere a
    chave [k], com o valor [v], na árvore binária de busca [t], preservando o
    invariante [BST]. Se a chave [k] já ocorre em [t], o valor associado a
    ela é substituído por [v]. *)

Fixpoint insert {V : Type} (x : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E => T E x v E
  | T l y v' r => if x <? y then T (insert x v l) y v' r
                 else if x >? y then T l y v' (insert x v r)
                      else T l x v r
  end.

(* begin hide *)
Inductive reflect (P : Prop) : bool -> Set :=
  | ReflectT :   P -> reflect P true
  | ReflectF : ~ P -> reflect P false.

Theorem iff_reflect : forall P b, (P <-> b = true) -> reflect P b.
Proof.
  intros P b H. destruct b.
  - apply ReflectT. rewrite H. reflexivity.
  - apply ReflectF. rewrite H. intros H'. inversion H'.
Qed.

Theorem reflect_iff : forall P b, reflect P b -> (P <-> b = true).
Proof.
  intros P b H; split.
  - intro H'.
    inv H.
    + reflexivity.
    + contradiction.
  - intro H'; subst.
    inv H; assumption.
Qed.

Lemma eqb_reflect : forall x y, reflect (x = y) (x =? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.eqb_eq.
Qed.

Lemma ltb_reflect : forall x y, reflect (x < y) (x <? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.ltb_lt.
Qed.

Lemma leb_reflect : forall x y, reflect (x <= y) (x <=? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.leb_le.
Qed.

#[export] Hint Resolve ltb_reflect leb_reflect eqb_reflect : bdestruct.

Ltac bdestruct X :=
  let H := fresh in let e := fresh "e" in
   evar (e: Prop);
   assert (H: reflect e X); subst e;
    [eauto with bdestruct
    | destruct H as [H|H];
       [ | try first [apply Nat.nlt_ge in H | apply Nat.nle_gt in H]]].
(* end hide *)

(** O predicado [BST] classifica corretamente os exemplos anteriores: *)

Example is_BST_ex :
  BST ex_tree.
Proof.
  unfold ex_tree.
  repeat (constructor; try lia).
Qed.

Example not_BST_ex :
  ~ BST NotBst.t.
Proof.
  unfold NotBst.t. intros contra.
  inv contra. inv H3. lia.
Qed.

(** *** Questão 1 *)
(** Prove que uma árvore vazia (de qualquer tipo) é uma árvore binária de busca. *)

Theorem empty_tree_BST : forall (V : Type),
    BST (@empty_tree V).
Proof.
  (* Introduz V como variável para provar o teorema usando V como exemplo. Ao aplicar a definição de
  BST_E (vazia), o coq compara o objeto em questão (vazio) com o construtor de árvores binárias de busca,
  reconhece que as defnições são iguais e, como não há parâmetros extras, a prova está concluída.*) 
  intros V. apply BST_E.
Qed.
  

(** *** Questão 2 *)
(** Prove que, se todos os nós de [t] satisfazem uma propriedade [P] e o
    par [(k, v)] também a satisfaz, então todos os nós de [insert k v t]
    satisfazem [P]: *)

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

(** *** Questão 3 *)
(** Prove que, ao receber uma árvore binária de busca como argumento, a
    função [insert] produz uma árvore binária de busca: *)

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
      


(** ** A correção das funções de busca [lookup] e [bound] *)

(** Qual é o comportamento esperado das funções [lookup] e [bound]? Ao
    procurarmos uma chave na árvore vazia com a função [lookup], devemos
    obter o valor %\emph{default}% [d]: *)

Theorem lookup_empty : forall (V : Type) (d : V) (k : key),
    lookup d k empty_tree = d.
Proof.
  auto.
Qed.

(** Se inserirmos a chave [k], com o valor [v], em uma árvore [t], então a
    busca por [k] em [insert k v t] com a função [lookup] retorna [v]: *)

Theorem lookup_insert_eq : forall (V : Type) (t : tree V) (d : V) (k : key) (v : V),
    lookup d k (insert k v t) = v.
Proof.
  induction t; intros; simpl.
  - bdestruct (k <? k); try lia; auto.
  - bdestruct (k <? k0); bdestruct (k0 <? k); simpl; try lia; auto.
    + bdestruct (k <? k0); bdestruct (k0 <? k); try lia; auto.
    + bdestruct (k <? k0); bdestruct (k0 <? k); try lia; auto.
    + bdestruct (k0 <? k0); try lia; auto.
Qed.

(** A tática [bdall], definida a seguir, simplifica essa prova, evitando
    passos repetitivos: *)

Ltac bdestruct_guard :=
  match goal with
  | |- context [ if ?X =? ?Y then _ else _ ] => bdestruct (X =? Y)
  | |- context [ if ?X <=? ?Y then _ else _ ] => bdestruct (X <=? Y)
  | |- context [ if ?X <? ?Y then _ else _ ] => bdestruct (X <? Y)
  end.

Ltac bdall :=
  repeat (simpl; bdestruct_guard; try lia; auto).

Theorem lookup_insert_eq' :
  forall (V : Type) (t : tree V) (d : V) (k : key) (v : V),
    lookup d k (insert k v t) = v.
Proof.
  induction t; intros; bdall.
Qed.

(** *** Questão 4 *)
(** Prove que, se [k] e [k'] são chaves distintas, a busca por [k'] em
    [insert k v t] com a função [lookup] retorna o mesmo resultado que a
    busca por [k'] em [t]: *)

Theorem lookup_insert_neq :
  forall (V : Type) (t : tree V) (d : V) (k k' : key) (v : V),
   k <> k' -> lookup d k' (insert k v t) = lookup d k' t.
Proof.
  intros V t d k k' v H. induction t.
  - bdall.
  - bdall.
Qed.


(** *** Questão 5 *)
(** A relação esperada entre as funções [bound] e [lookup] é que, se
    [bound k t] retorna [false], então [lookup d k t] retorna o valor
    %\emph{default}% [d]. Prove esse fato, expresso pelo seguinte
    teorema: *)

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


(** ** Remoção *)

(** A terceira operação fundamental de árvores binárias de busca é a
    remoção. Remover a chave [x] de uma árvore [T l y v r] com [x <> y] é
    simples: basta remover [x] recursivamente da subárvore adequada. O caso
    interessante ocorre quando [x = y], isto é, quando queremos remover a
    raiz. Se a subárvore à direita [r] for vazia, o resultado é simplesmente
    a subárvore à esquerda [l]. Caso contrário, a raiz é substituída pelo
    %\emph{sucessor}% de [y], ou seja, pela menor chave de [r] (com o seu
    valor), que é então removida de [r]. Essa estratégia é conhecida como
    %\emph{remoção de Hibbard}%.

    A função [remove_min l k v r] recebe os componentes de uma árvore não
    vazia [T l k v r] e retorna uma tripla [(m, w, t')], em que [m] é a menor
    chave da árvore, [w] é o valor associado a [m], e [t'] é a árvore obtida
    removendo-se [m]. Receber os componentes de uma árvore não vazia, em vez
    de uma árvore qualquer, evita ter de tratar o caso da árvore vazia, que
    não possui menor chave. *)

Fixpoint remove_min {V : Type} (l : tree V) (k : key) (v : V) (r : tree V)
  : key * V * tree V :=
  match l with
  | E => (k, v, r)
  | T ll lk lv lr =>
      let '(m, w, l') := remove_min ll lk lv lr in (m, w, T l' k v r)
  end.

(** A função [delete x t] remove a chave [x] da árvore [t], seguindo a
    estratégia descrita acima: *)

Fixpoint delete {V : Type} (x : key) (t : tree V) : tree V :=
  match t with
  | E => E
  | T l y v r =>
      if x <? y then T (delete x l) y v r
      else if x >? y then T l y v (delete x r)
           else match r with
                | E => l
                | T rl rk rv rr =>
                    let '(m, w, r') := remove_min rl rk rv rr in T l m w r'
                end
  end.

(** Por exemplo, ao removermos a raiz [4] da árvore [ex_tree], ela é
    substituída pela chave [5], que é a menor chave da subárvore à
    direita: *)

Example delete_ex :
  delete 4 ex_tree = (T (T E 2 "two" E) 5 "five" E)%string.
Proof. reflexivity. Qed.

(** Nas provas a seguir, pode ser útil o lema abaixo, segundo o qual, se
    todos os nós de uma árvore satisfazem a propriedade [P] e [P] implica
    [Q], então todos os nós da árvore satisfazem [Q]: *)

Lemma ForallT_impl : forall (V : Type) (P Q : key -> V -> Prop) (t : tree V),
    (forall k v, P k v -> Q k v) -> ForallT P t -> ForallT Q t.
Proof.
  intros V P Q t HPQ; induction t as [| l IHl k v r IHr]; simpl; auto.
  intros [Hk [Hl Hr]]. auto.
Qed.

(** Também será útil decompor o resultado de [remove_min] sem perder a
    informação sobre a sua origem. Para isso, utilize a tática
    [destruct (remove_min l k v r) as [[m w] t'] eqn:Hrm]. *)

(** *** Questão 6 *)
(** Prove que, se todos os nós de [T l k v r] satisfazem uma propriedade
    [P], então o par [(m, w)] removido por [remove_min] e todos os nós da
    árvore resultante também satisfazem [P]: *)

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

(** *** Questão 7 *)
(** Prove que [remove_min], aplicada aos componentes de uma árvore binária
    de busca, retorna uma árvore binária de busca cujas chaves são todas
    maiores do que a chave removida: *)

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

(** *** Questão 8 *)
(** Prove que, se todos os nós de [t] satisfazem uma propriedade [P], então
    todos os nós de [delete k t] também a satisfazem: *)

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

(** *** Questão 9 *)
(** Prove que, ao receber uma árvore binária de busca como argumento, a
    função [delete] produz uma árvore binária de busca: *)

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