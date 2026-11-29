import Langlands.Covering.BrylinskiDeligne.SteinbergPresentation
import Langlands.Covering.KazhdanPatterson.RootLiftConjugation

/-! # The Steinberg presentation on the standard special-linear root coordinates -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (diag2n toGL transvection)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped commutatorElement

/-- A type A root is an ordered pair of distinct coordinates. -/
abbrev TypeARoot (m : ℕ) := {ij : Fin m × Fin m // ij.1 ≠ ij.2}

namespace TypeARoot

variable {m : ℕ}

/-- Reverse a pair to obtain the opposite root. -/
def opposite (α : TypeARoot m) : TypeARoot m :=
  ⟨α.val.swap, α.property.symm⟩

private theorem outer_ne_of_match {α β : TypeARoot m} (h : β ≠ α.opposite)
    (hm : α.val.2 = β.val.1) : α.val.1 ≠ β.val.2 := by
  intro hn
  apply h
  exact Subtype.ext (Prod.ext hm.symm hn.symm)

private theorem outer_ne_of_reverseMatch {α β : TypeARoot m} (h : β ≠ α.opposite)
    (hm : β.val.2 = α.val.1) : β.val.1 ≠ α.val.2 := by
  intro hn
  apply h
  exact Subtype.ext (Prod.ext hn hm)

/-- The simple root on the `i`-th adjacent pair. -/
def simple (i : Fin m) : TypeARoot (m + 1) :=
  ⟨(i.castSucc, i.succ), (Fin.castSucc_lt_succ (i := i)).ne⟩

end TypeARoot

/-- The Steinberg relators for type `A_r`. The nonempty commutator lists have one
term, with coefficient `+1` for consecutive pairs and `-1` for the reverse order. -/
def typeASteinbergData (r : ℕ) : SteinbergPresentationData (TypeARoot (r + 1)) where
  rank := if r = 1 then .one else .atLeastTwo
  opposite := TypeARoot.opposite
  opposite_involutive α := Subtype.ext (Prod.swap_swap α.val)
  commutatorTerms α β h :=
    if hm : α.val.2 = β.val.1 then
      [⟨⟨(α.val.1, β.val.2), TypeARoot.outer_ne_of_match h hm⟩, 1, 1, 1⟩]
    else if hn : β.val.2 = α.val.1 then
      [⟨⟨(β.val.1, α.val.2), TypeARoot.outer_ne_of_reverseMatch h hn⟩, 1, 1, -1⟩]
    else []

variable {m r : ℕ} {F : Type*} [Field F]

/-- The standard root matrix of `SL_m(F)`. -/
def typeARootPoint (α : TypeARoot m) (t : F) : SpecialLinearGroup (Fin m) F :=
  transvection α.property t

/-- The matrix commutator of two consecutive root transvections. -/
theorem transvection_commutator_consecutive (i j k : Fin m)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t u : F) :
    ⁅transvection hij t, transvection hjk u⁆ = transvection hik (t * u) := by
  have hm : transvection hij t * transvection hjk u =
      transvection hik (t * u) * (transvection hjk u * transvection hij t) := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hik.symm, Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm,
      add_zero]
    abel
  rw [commutatorElement_def, hm]
  group

/-- Roots with no concatenated pair of endpoints give commuting transvections. -/
theorem transvection_commutator_disjoint (i j k l : Fin m)
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) (t u : F) :
    ⁅transvection hij t, transvection hkl u⁆ = 1 := by
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.single_mul_single_of_ne _ _ _ _ hli, add_zero]
  abel

private theorem typeARootPoint_commutator (α β : TypeARoot (r + 1))
    (h : β ≠ (typeASteinbergData r).opposite α) (t u : F) :
    ⁅typeARootPoint α t, typeARootPoint β u⁆ =
      (typeASteinbergData r).commutatorProduct typeARootPoint α β h t u := by
  obtain ⟨⟨i, j⟩, hij⟩ := α
  obtain ⟨⟨k, l⟩, hkl⟩ := β
  change i ≠ j at hij
  change k ≠ l at hkl
  change (⟨(k, l), hkl⟩ : TypeARoot (r + 1)) ≠ TypeARoot.opposite ⟨(i, j), hij⟩ at h
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  change ⁅transvection hij t, transvection hkl u⁆ = _
  by_cases hm : j = k
  · subst k
    rw [dite_eq_left rfl]
    simpa [typeARootPoint, SteinbergCommTerm.parameter] using
      transvection_commutator_consecutive i j l hij hkl
        (TypeARoot.outer_ne_of_match h rfl) t u
  · rw [dite_eq_right hm]
    by_cases hn : l = i
    · subst l
      rw [dite_eq_left rfl]
      have hc := transvection_commutator_consecutive k i j hkl hij (Ne.symm hm) u t
      rw [← commutatorElement_inv, hc, Matrix.SpecialLinearGroup.transvection_inv]
      simp [typeARootPoint, SteinbergCommTerm.parameter, mul_comm]
    · rw [dite_eq_right hn]
      exact transvection_commutator_disjoint i j k l hij hkl hm hn t u

private theorem rootWeylMatrix_neg (α : TypeARoot m) (a : Fˣ) :
    rootWeylMatrix α.val.1 α.val.2 α.property (-a) =
      (rootWeylMatrix α.val.1 α.val.2 α.property a)⁻¹ := by
  simp [rootWeylMatrix, mul_inv_rev, Matrix.SpecialLinearGroup.transvection_inv, mul_assoc]

private theorem typeARootPoint_weylWord (α : TypeARoot (r + 1)) (a : Fˣ) :
    (typeASteinbergData r).weylWord typeARootPoint α a =
      rootWeylMatrix α.val.1 α.val.2 α.property a := by
  simp only [SteinbergPresentationData.weylWord, typeARootPoint, rootWeylMatrix, mul_assoc,
    Units.val_inv_eq_inv_val]
  rfl

private theorem typeARootPoint_rankOne (α : TypeARoot (r + 1)) (a : Fˣ) (t : F) :
    (typeASteinbergData r).weylWord typeARootPoint α a * typeARootPoint α t *
      (typeASteinbergData r).weylWord typeARootPoint α (-a) =
      typeARootPoint ((typeASteinbergData r).opposite α) (-((a : F) ^ (-2 : ℤ)) * t) := by
  rw [typeARootPoint_weylWord, typeARootPoint_weylWord, rootWeylMatrix_neg]
  let d (j : Fin (r + 1)) : Fˣ :=
    if j = α.val.1 then -a⁻¹ else if j = α.val.2 then a else 1
  have h := monomial_conj_transvection (rootWeylMatrix α.val.1 α.val.2 α.property a)
    (Equiv.swap α.val.1 α.val.2) d (toGL_rootWeylMatrix _ _ _ _) α.property t
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  have hd : (↑(d α.val.1 / d α.val.2) : F) = -((a : F) ^ (-2 : ℤ)) := by
    simp [d, α.property.symm, zpow_neg, pow_two, div_eq_mul_inv]
  rw [hd] at h
  exact h

/-- The standard root matrices satisfy the rank-dependent Steinberg relators. -/
theorem typeARootPoint_satisfiesSteinberg :
    (typeASteinbergData r).SatisfiesSteinbergRelations (typeARootPoint (F := F)) := by
  refine ⟨fun α s t => (Matrix.SpecialLinearGroup.transvection_add α.property s t).symm, ?_⟩
  change match (if r = 1 then SteinbergRank.one else .atLeastTwo) with
    | .one => _
    | .atLeastTwo => _
  split
  · exact typeARootPoint_rankOne
  · exact typeARootPoint_commutator

private theorem typeARootPoint_torusWord (α : TypeARoot (r + 1)) (a : Fˣ) :
    (typeASteinbergData r).torusWord typeARootPoint α a = diag2n α.property (a : F) a.ne_zero := by
  rw [SteinbergPresentationData.torusWord, typeARootPoint_weylWord, typeARootPoint_weylWord]
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_rootWeylMatrix_mul_negOne]
  apply Units.ext
  change (diagonalUnits _).val = (diag2n α.property (a : F) a.ne_zero).val
  rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.SpecialLinearGroup.diag2n_coe]
  congr 1
  funext j
  split_ifs <;> simp [Units.val_inv_eq_inv_val]

/-- The torus words of opposite pairs in the actual group are multiplicative. -/
theorem typeARootPoint_satisfiesTorus :
    (typeASteinbergData r).SatisfiesTorusRelations (typeARootPoint (F := F)) := by
  intro α a b
  rw [typeARootPoint_torusWord, typeARootPoint_torusWord, typeARootPoint_torusWord]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  split_ifs <;> simp [mul_comm]

/-- The Steinberg group for the standard coordinates of the special linear group. -/
abbrev TypeASteinbergGroup (r : ℕ) (F : Type*) [Field F] :=
  SteinbergGroup F (typeASteinbergData r)

/-- The homomorphism from one additive root group into the Steinberg group. -/
def typeASteinbergRootHom (α : TypeARoot (r + 1)) : Multiplicative F →* TypeASteinbergGroup r F where
  toFun t := SteinbergGroup.rootGenerator (typeASteinbergData r) α t.toAdd
  map_one' := by
    let x := SteinbergGroup.rootGenerator (F := F) (typeASteinbergData r)
    have h : x α 0 * x α 0 = x α 0 := by
      simpa only [zero_add] using
        (SteinbergGroup.rootGenerator_satisfiesSteinbergRelations (F := F) (typeASteinbergData r)).1 α 0 0
    change x α 0 = 1
    exact mul_right_cancel (h.trans (one_mul _).symm)
  map_mul' t u :=
    ((SteinbergGroup.rootGenerator_satisfiesSteinbergRelations (F := F) (typeASteinbergData r)).1
      α t.toAdd u.toAdd).symm

/-- Send the type A Steinberg generators to the actual transvections. -/
def typeASteinbergProjection (r : ℕ) (F : Type*) [Field F] :
    TypeASteinbergGroup r F →* SpecialLinearGroup (Fin (r + 1)) F :=
  SteinbergGroup.evaluate (typeASteinbergData r) typeARootPoint typeARootPoint_satisfiesSteinberg

@[simp]
theorem typeASteinbergProjection_rootGenerator (α : TypeARoot (r + 1)) (t : F) :
    typeASteinbergProjection r F (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) =
      typeARootPoint α t :=
  SteinbergGroup.evaluate_rootGenerator _ _ _ _ _

/-- Send the quotient by the torus defects to the actual special linear group. -/
def typeATorusQuotientProjection (r : ℕ) (F : Type*) [Field F] :
    TorusDefectQuotient F (typeASteinbergData r) →* SpecialLinearGroup (Fin (r + 1)) F :=
  TorusDefectQuotient.evaluate (typeASteinbergData r) typeARootPoint
    typeARootPoint_satisfiesSteinberg typeARootPoint_satisfiesTorus

/-- The projection factors through the quotient that kills the torus defects. -/
theorem typeASteinbergProjection_eq_comp :
    typeASteinbergProjection r F =
      (typeATorusQuotientProjection r F).comp
        (SteinbergGroup.toTorusDefectQuotient (typeASteinbergData r)) :=
  (SteinbergGroup.evaluate_comp_toTorusDefectQuotient _ _ _ _).symm

@[simp]
theorem typeASteinbergProjection_torusDefect (α : TypeARoot (r + 1)) (a b : Fˣ) :
    typeASteinbergProjection r F (SteinbergGroup.torusDefect (typeASteinbergData r) α a b) = 1 := by
  let D := typeASteinbergData r
  have h : SteinbergGroup.torusDefect D α a b ∈ (SteinbergGroup.toTorusDefectQuotient D).ker := by
    rw [SteinbergGroup.ker_toTorusDefectQuotient]
    apply Subgroup.subset_normalClosure
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨α, a, b, rfl⟩
  rw [typeASteinbergProjection_eq_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp h, map_one]

/-- The projection onto the actual matrix group is surjective. -/
theorem typeASteinbergProjection_surjective (r : ℕ) (F : Type*) [Field F] :
    Function.Surjective (typeASteinbergProjection r F) := by
  cases r with
  | zero =>
    intro g
    let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨1, Subsingleton.elim _ g⟩
  | succ r =>
    intro g
    let q := typeASteinbergProjection (r + 1) F
    change g ∈ q.range
    have hroot (i j : Fin (r + 1 + 1)) (hij : i ≠ j) (t : F) :
        transvection hij t ∈ q.range :=
      ⟨SteinbergGroup.rootGenerator (typeASteinbergData (r + 1)) ⟨(i, j), hij⟩ t,
        typeASteinbergProjection_rootGenerator _ _⟩
    apply Matrix.SpecialLinearGroup.diagonal_transvection_induction' (· ∈ q.range) g _ hroot
      (fun _ _ => q.range.mul_mem)
    intro i j hij t ht
    let α : TypeARoot (r + 1 + 1) := ⟨(i, j), hij⟩
    have hd : (typeASteinbergData (r + 1)).torusWord typeARootPoint α (Units.mk0 t ht) =
        diag2n hij t ht := typeARootPoint_torusWord α (Units.mk0 t ht)
    rw [← hd]
    unfold SteinbergPresentationData.torusWord SteinbergPresentationData.weylWord
    repeat' apply q.range.mul_mem
    all_goals apply hroot

end Langlands.KazhdanPatterson
