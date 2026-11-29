import Langlands.Cohomology.Bicosimplicial.AlexanderWhitney

/-!
# Formal operators on bicosimplicial objects

Morphisms of `SimplexCategory` encoded by lists of values, integer combinations of the maps
`F(α × β)` of a functor `F : SimplexCategory × SimplexCategory ⥤ C`, and matrices of such
combinations between finite families of summands.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod
open scoped Simplicial

namespace Langlands.Cohomology.Bicosimplicial.Formal

/-! ### Morphisms of `SimplexCategory` from lists of values -/

/-- The prefix maximum `max (l[0], …, l[i])` of a list of natural numbers, with missing
entries read as `0`. -/
def pmax (l : List ℕ) : ℕ → ℕ
  | 0 => l.getD 0 0
  | i + 1 => max (pmax l i) (l.getD (i + 1) 0)

lemma pmax_mono (l : List ℕ) : Monotone (pmax l) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- The value at `i` of the monotone map `[m] → [n]` encoded by the list `l`: the prefix
maximum of `l` at `i`, truncated at `n`. -/
def valOf (n : ℕ) (l : List ℕ) (i : ℕ) : ℕ := min n (pmax l i)

lemma valOf_le (n : ℕ) (l : List ℕ) (i : ℕ) : valOf n l i ≤ n := min_le_left _ _

lemma valOf_mono (n : ℕ) (l : List ℕ) : Monotone (valOf n l) :=
  fun _ _ h => min_le_min_left _ (pmax_mono l h)

/-- The morphism `⦋m⦌ ⟶ ⦋n⦌` encoded by a list of values. When `l` is the list of values
of a monotone map `[m] → [n]`, it is that map. -/
def ofList (m n : ℕ) (l : List ℕ) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨valOf n l i, Nat.lt_succ_of_le (valOf_le n l i)⟩
      monotone' := fun _ _ h => Fin.mk_le_mk.mpr (valOf_mono n l h) }

lemma ofList_val (m n : ℕ) (l : List ℕ) (i : Fin (m + 1)) :
    (((ofList m n l).toOrderHom i : Fin (n + 1)) : ℕ) = valOf n l i := rfl

lemma getD_map_range (g : ℕ → ℕ) {m i : ℕ} (hi : i ≤ m) :
    ((List.range (m + 1)).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma pmax_map_range {g : ℕ → ℕ} (hg : Monotone g) (m : ℕ) :
    ∀ i, i ≤ m → pmax ((List.range (m + 1)).map g) i = g i
  | 0, h => getD_map_range g h
  | i + 1, h => by
      rw [pmax, pmax_map_range hg m i (by omega), getD_map_range g h]
      exact max_eq_right (hg (Nat.le_succ i))

lemma valOf_map_range {g : ℕ → ℕ} (hg : Monotone g) {m n i : ℕ} (hi : i ≤ m)
    (hgn : g i ≤ n) : valOf n ((List.range (m + 1)).map g) i = g i := by
  rw [valOf, pmax_map_range hg m i hi]
  exact min_eq_right hgn

/-- A morphism `⦋m⦌ ⟶ ⦋n⦌` whose values are given by a monotone function `g` is encoded by
the list of values of `g` on `0, …, m`. -/
lemma eq_ofList {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ℕ → ℕ) (hg : Monotone g)
    (hf : ∀ x : Fin (m + 1), ((f.toOrderHom x : Fin (n + 1)) : ℕ) = g x) :
    f = ofList m n ((List.range (m + 1)).map g) := by
  refine hom_ext_of_val fun x => ?_
  rw [ofList_val, valOf_map_range hg (Nat.lt_succ_iff.mp x.isLt)
    (by rw [← hf]; exact Nat.lt_succ_iff.mp (f.toOrderHom x).isLt), hf]

/-- The list of values of the composite of the maps encoded by `l` and `l'`. -/
def compList (m n k : ℕ) (l l' : List ℕ) : List ℕ :=
  (List.range (m + 1)).map fun i => valOf k l' (valOf n l i)

lemma ofList_comp (m n k : ℕ) (l l' : List ℕ) :
    ofList m n l ≫ ofList n k l' = ofList m k (compList m n k l l') := by
  refine hom_ext_of_val fun x => ?_
  change valOf k l' (valOf n l x) = valOf k (compList m n k l l') x
  rw [compList, valOf_map_range (g := fun i => valOf k l' (valOf n l i))
    (fun _ _ h => valOf_mono k l' (valOf_mono n l h)) (Nat.lt_succ_iff.mp x.isLt)
    (valOf_le _ _ _)]

lemma ofList_range (n : ℕ) : ofList n n (List.range (n + 1)) = 𝟙 _ := by
  have h := eq_ofList (𝟙 ⦋n⦌) (fun i => i) (fun _ _ h => h) (fun _ => rfl)
  rw [List.map_id'] at h
  exact h.symm

/-- The values of the coface `δ i : [n] → [n + 1]`. -/
def deltaList (n i : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun k => if k < i then k else k + 1

lemma δ_eq_ofList (n : ℕ) (i : Fin (n + 2)) :
    SimplexCategory.δ i = ofList n (n + 1) (deltaList n i) :=
  eq_ofList _ _ (fun a b h => by split_ifs <;> omega)
    (fun x => δ_toOrderHom_val i x)

/-- The values of the face `subinterval j l : [l] → [n]`, `i ↦ i + j`. -/
def segList (j l : ℕ) : List ℕ := (List.range (l + 1)).map fun i => i + j

lemma subinterval_eq_ofList {n : ℕ} (j l : ℕ) (h : j + l ≤ n) :
    SimplexCategory.subinterval j l h = ofList l n (segList j l) :=
  eq_ofList _ _ (fun _ _ h => Nat.add_le_add_right h j)
    (fun x => subinterval_toOrderHom_val j l h x)

/-! ### Formal integer combinations -/

/-- A formal term: an integer coefficient and a pair of lists of natural numbers, interpreted
through `ofList` as the two components of a morphism of `SimplexCategory × SimplexCategory`.
Different pairs of lists can encode the same morphism. -/
abbrev Term := ℤ × List ℕ × List ℕ

/-- The composite of two formal terms from bidegree `s` through `t` to `u`. -/
def compT (s t u : ℕ × ℕ) (x y : Term) : Term :=
  (x.1 * y.1, compList s.1 t.1 u.1 x.2.1 y.2.1, compList s.2 t.2 u.2 x.2.2 y.2.2)

/-- The composite of two formal combinations, term by term. -/
def compL (s t u : ℕ × ℕ) (L L' : List Term) : List Term :=
  L.flatMap fun x => L'.map fun y => compT s t u x y

/-- Strict lexicographic order on lists of natural numbers. -/
def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: l, b :: l' => decide (a < b) || (decide (a = b) && listLt l l')

/-- Strict lexicographic order on pairs of value lists. -/
def keyLt (x y : List ℕ × List ℕ) : Bool :=
  listLt x.1 y.1 || (decide (x.1 = y.1) && listLt x.2 y.2)

/-- Insertion of a term into a sorted combination. The coefficients of terms with identical
pairs of lists are added, and zero coefficients are dropped. -/
def ins (x : Term) : List Term → List Term
  | [] => if x.1 = 0 then [] else [x]
  | y :: L =>
    if x.2 = y.2 then (if x.1 + y.1 = 0 then L else (x.1 + y.1, y.2) :: L)
    else if keyLt x.2 y.2 then (if x.1 = 0 then y :: L else x :: y :: L)
    else y :: ins x L

/-- The normal form of a formal combination. It is sorted by the pairs of lists, the
coefficients of terms with identical pairs are added, and zero coefficients are dropped. Equal
normal forms give equal interpretations (`interp_eq_of_normalize_eq`). The converse fails,
because different pairs of lists can encode the same morphism. -/
def normalize (L : List Term) : List Term := L.foldr ins []

/-! ### Interpretation -/

section Interp

variable {C : Type*} [Category* C] [Preadditive C] (F : SimplexCategory × SimplexCategory ⥤ C)

/-- The map `F(α × β)` for the morphisms `α, β` encoded by a pair of value lists. -/
def termMap (s t : ℕ × ℕ) (x : List ℕ × List ℕ) :
    F.obj (⦋s.1⦌, ⦋s.2⦌) ⟶ F.obj (⦋t.1⦌, ⦋t.2⦌) :=
  F.map (ofList s.1 t.1 x.1 ×ₘ ofList s.2 t.2 x.2)

/-- The interpretation of a formal combination as a morphism
`F([s.1], [s.2]) ⟶ F([t.1], [t.2])`. -/
def interp (s t : ℕ × ℕ) (L : List Term) : F.obj (⦋s.1⦌, ⦋s.2⦌) ⟶ F.obj (⦋t.1⦌, ⦋t.2⦌) :=
  (L.map fun x => x.1 • termMap F s t x.2).sum

variable {F}

@[simp]
lemma interp_nil (s t : ℕ × ℕ) : interp F s t [] = 0 := by
  simp [interp]

lemma interp_cons (s t : ℕ × ℕ) (x : Term) (L : List Term) :
    interp F s t (x :: L) = x.1 • termMap F s t x.2 + interp F s t L := by
  simp [interp]

lemma interp_append (s t : ℕ × ℕ) (L L' : List Term) :
    interp F s t (L ++ L') = interp F s t L + interp F s t L' := by
  simp [interp]

lemma interp_flatMap {α : Type*} (s t : ℕ × ℕ) (T : List α) (g : α → List Term) :
    interp F s t (T.flatMap g) = (T.map fun a => interp F s t (g a)).sum := by
  induction T with
  | nil => simp
  | cons a T ih => rw [List.flatMap_cons, interp_append, ih, List.map_cons, List.sum_cons]

lemma interp_neg (s t : ℕ × ℕ) (L : List Term) :
    interp F s t (L.map fun x => (-x.1, x.2)) = -interp F s t L := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons, interp_cons, interp_cons, ih, neg_add, neg_smul]

omit [Preadditive C] in
lemma termMap_comp (s t u : ℕ × ℕ) (x y : List ℕ × List ℕ) :
    termMap F s t x ≫ termMap F t u y =
      termMap F s u (compList s.1 t.1 u.1 x.1 y.1, compList s.2 t.2 u.2 x.2 y.2) := by
  rw [termMap, termMap, termMap, ← ofList_comp, ← ofList_comp]
  exact (F.map_comp _ _).symm

lemma termMap_comp_interp (s t u : ℕ × ℕ) (x : Term) (L' : List Term) :
    x.1 • (termMap F s t x.2 ≫ interp F t u L') =
      interp F s u (L'.map fun y => compT s t u x y) := by
  induction L' with
  | nil => simp
  | cons y L' ih =>
    rw [interp_cons, Preadditive.comp_add, Preadditive.comp_zsmul, smul_add, ih, List.map_cons,
      interp_cons, termMap_comp, smul_smul]
    rfl

lemma interp_comp (s t u : ℕ × ℕ) (L L' : List Term) :
    interp F s t L ≫ interp F t u L' = interp F s u (compL s t u L L') := by
  induction L with
  | nil => simp [compL]
  | cons x L ih =>
    rw [interp_cons, Preadditive.add_comp, ih, compL, compL, List.flatMap_cons, interp_append,
      Preadditive.zsmul_comp, termMap_comp_interp]

lemma interp_ins (s t : ℕ × ℕ) (x : Term) (L : List Term) :
    interp F s t (ins x L) = x.1 • termMap F s t x.2 + interp F s t L := by
  induction L with
  | nil =>
    unfold ins
    split_ifs with h
    · simp [h]
    · rw [interp_cons]
  | cons y L ih =>
    unfold ins
    split_ifs with h₁ h₂ h₃ h₄
    · rw [interp_cons, h₁, ← add_assoc, ← add_smul, h₂, zero_smul, zero_add]
    · rw [interp_cons, interp_cons, h₁, ← add_assoc, ← add_smul]
    · rw [h₄, zero_smul, zero_add]
    · rw [interp_cons]
    · rw [interp_cons, interp_cons, ih]
      abel

lemma interp_normalize (s t : ℕ × ℕ) (L : List Term) :
    interp F s t (normalize L) = interp F s t L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change interp F s t (ins x (normalize L)) = _
    rw [interp_ins, ih, interp_cons]

lemma interp_eq_of_normalize_eq {s t : ℕ × ℕ} {L L' : List Term}
    (h : normalize L = normalize L') : interp F s t L = interp F s t L' := by
  rw [← interp_normalize s t L, h, interp_normalize]

end Interp

/-! ### Matrices of formal combinations between families of summands -/

/-- A matrix of formal combinations, indexed by source and target bidegrees. -/
abbrev Mat := ℕ × ℕ → ℕ × ℕ → List Term

/-- The sum of two matrices. -/
def addM (M N : Mat) : Mat := fun s t => M s t ++ N s t

/-- The negative of a matrix. -/
def negM (M : Mat) : Mat := fun s t => (M s t).map fun x => (-x.1, x.2)

/-- The difference of two matrices. -/
def subM (M N : Mat) : Mat := addM M (negM N)

/-- The identity matrix. -/
def idM : Mat := fun s t => if s = t then [(1, List.range (s.1 + 1), List.range (s.2 + 1))] else []

/-- The zero matrix. -/
def zeroM : Mat := fun _ _ => []

/-- The product of two matrices, first `M` then `N`, summed over the intermediate
bidegrees `T`. -/
def mulM (T : List (ℕ × ℕ)) (M N : Mat) : Mat :=
  fun s u => T.flatMap fun t => compL s t u (M s t) (N t u)

/-- The check that two matrices have the same normal forms at all entries indexed by `SA`
and `SB`. -/
def eqM (SA SB : List (ℕ × ℕ)) (M M' : Mat) : Bool :=
  SA.all fun s => SB.all fun t => decide (normalize (M s t) = normalize (M' s t))

section Summands

variable {C : Type*} [Category* C] [Preadditive C] (F : SimplexCategory × SimplexCategory ⥤ C)

/-- A presentation of an object `X` as a direct sum of the objects `F([s.1], [s.2])` over a
duplicate-free list `S` of bidegrees: inclusions, a descent construction, and joint
epimorphicity of the inclusions. -/
structure Summands (X : C) where
  /-- The bidegrees of the summands. -/
  S : List (ℕ × ℕ)
  nodup : S.Nodup
  /-- The inclusion of a summand. -/
  ι : (s : ℕ × ℕ) → F.obj (⦋s.1⦌, ⦋s.2⦌) ⟶ X
  /-- The morphism out of `X` with prescribed restrictions to the summands. -/
  desc : {Y : C} → ((s : ℕ × ℕ) → F.obj (⦋s.1⦌, ⦋s.2⦌) ⟶ Y) → (X ⟶ Y)
  ι_desc {Y : C} (f : (s : ℕ × ℕ) → F.obj (⦋s.1⦌, ⦋s.2⦌) ⟶ Y) (s : ℕ × ℕ) (hs : s ∈ S) :
    ι s ≫ desc f = f s
  hom_ext {Y : C} (f g : X ⟶ Y) (h : ∀ s ∈ S, ι s ≫ f = ι s ≫ g) : f = g

variable {F}

/-- The morphism `X ⟶ Y` given by a matrix of formal combinations. -/
def interpM {X Y : C} (A : Summands F X) (B : Summands F Y) (M : Mat) : X ⟶ Y :=
  A.desc fun s => ∑ t ∈ B.S.toFinset, interp F s t (M s t) ≫ B.ι t

variable {X Y Z : C} (A : Summands F X) (B : Summands F Y) (D : Summands F Z)

lemma ι_interpM (M : Mat) (s : ℕ × ℕ) (hs : s ∈ A.S) :
    A.ι s ≫ interpM A B M = ∑ t ∈ B.S.toFinset, interp F s t (M s t) ≫ B.ι t :=
  A.ι_desc _ s hs

lemma interpM_congr {M M' : Mat}
    (h : ∀ s ∈ A.S, ∀ t ∈ B.S, interp F s t (M s t) = interp F s t (M' s t)) :
    interpM A B M = interpM A B M' :=
  A.hom_ext _ _ fun s hs => by
    rw [ι_interpM A B M s hs, ι_interpM A B M' s hs]
    exact Finset.sum_congr rfl fun t ht => by rw [h s hs t (List.mem_toFinset.mp ht)]

lemma interpM_eq_of_eqM {M M' : Mat} (h : eqM A.S B.S M M' = true) :
    interpM A B M = interpM A B M' :=
  interpM_congr A B fun s hs t ht => interp_eq_of_normalize_eq
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht))

lemma interpM_comp (M N : Mat) :
    interpM A B M ≫ interpM B D N = interpM A D (mulM B.S M N) := by
  refine A.hom_ext _ _ fun s hs => ?_
  rw [← Category.assoc, ι_interpM A B M s hs, ι_interpM A D _ s hs, Preadditive.sum_comp]
  have key : ∀ t ∈ B.S.toFinset, (interp F s t (M s t) ≫ B.ι t) ≫ interpM B D N =
      ∑ u ∈ D.S.toFinset, interp F s u (compL s t u (M s t) (N t u)) ≫ D.ι u := by
    intro t ht
    rw [Category.assoc, ι_interpM B D N t (List.mem_toFinset.mp ht), Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Category.assoc, interp_comp]
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Preadditive.sum_comp, mulM, interp_flatMap, List.sum_toFinset _ B.nodup]

lemma interpM_add (M N : Mat) :
    interpM A B M + interpM A B N = interpM A B (addM M N) := by
  refine A.hom_ext _ _ fun s hs => ?_
  rw [Preadditive.comp_add, ι_interpM A B M s hs, ι_interpM A B N s hs, ι_interpM A B _ s hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [addM, interp_append, Preadditive.add_comp]

lemma interpM_neg (M : Mat) : -interpM A B M = interpM A B (negM M) := by
  refine A.hom_ext _ _ fun s hs => ?_
  rw [Preadditive.comp_neg, ι_interpM A B M s hs, ι_interpM A B _ s hs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [negM, interp_neg, Preadditive.neg_comp]

lemma interpM_sub (M N : Mat) :
    interpM A B M - interpM A B N = interpM A B (subM M N) := by
  rw [sub_eq_add_neg, interpM_neg, interpM_add, subM]

lemma interpM_zero : interpM A B zeroM = 0 := by
  refine A.hom_ext _ _ fun s hs => ?_
  rw [ι_interpM A B _ s hs, Limits.comp_zero]
  exact Finset.sum_eq_zero fun t _ => by rw [zeroM, interp_nil, Limits.zero_comp]

lemma interpM_id : interpM A A idM = 𝟙 X := by
  refine A.hom_ext _ _ fun s hs => ?_
  rw [ι_interpM A A _ s hs, Category.comp_id,
    Finset.sum_eq_single_of_mem s (List.mem_toFinset.mpr hs)
      (fun t _ hts => by rw [idM, ite_eq_right (Ne.symm hts), interp_nil, Limits.zero_comp]),
    idM, ite_eq_left rfl, interp_cons, interp_nil, add_zero, one_smul, termMap, ofList_range,
    ofList_range, ← prod_id, F.map_id, Category.id_comp]

end Summands

end Langlands.Cohomology.Bicosimplicial.Formal
