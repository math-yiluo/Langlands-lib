import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationDiagonal
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalLine

/-! # The extremal line for the parabolic Lie action -/

set_option autoImplicit false

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.RealReductive
open scoped TensorProduct
open private translationWeight_left_eq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalLine
open private exteriorOccurrences exteriorOccurrences_bounds from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m : ℕ}

/-- The coordinate generator with every exterior factor supported on `S` and
every dual exterior factor supported on `T`. -/
def translationExtremalVector (m : ℕ) (S T : TranslationSubset n p) :
    TranslationTensorIndex n p m → ℂ :=
  translationCoordinates n p m (translationTensorBasis n p m (fun _ => (S, T)))

/-- The three grades determined by the exterior and dual exterior subsets. -/
def translationExtremalGrade (S T : TranslationSubset n p) (i : Fin n) : ℤ :=
  if i ∈ S.val then 1 else if i ∈ T.val then -1 else 0

private theorem extremalWeight_left (S T : TranslationSubset n p) (hST : Disjoint S.val T.val)
    {i : Fin n} (hi : i ∈ S.val) :
    translationIndexWeight (fun _ => (S, T) : TranslationTensorIndex n p m) i = (m : ℝ) := by
  have hn : i ∉ T.val := fun h => Finset.disjoint_left.mp hST hi h
  simp [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences, hi, hn]

private theorem extremalWeight_right (S T : TranslationSubset n p) (hST : Disjoint S.val T.val)
    {i : Fin n} (hi : i ∈ T.val) :
    translationIndexWeight (fun _ => (S, T) : TranslationTensorIndex n p m) i = -(m : ℝ) := by
  have hn : i ∉ S.val := fun h => Finset.disjoint_left.mp hST h hi
  simp [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences, hi, hn]

private theorem translationIndex_eq_of_saturated (S T : TranslationSubset n p)
    (v : TranslationTensorIndex n p m)
    (hS : ∀ i ∈ S.val, translationIndexWeight v i = m)
    (hT : ∀ i ∈ T.val, translationIndexWeight v i = -(m : ℝ)) :
    v = fun _ => (S, T) := by
  let v' : TranslationTensorIndex n p m := fun j => (v j).swap
  have h' (i : Fin n) (hi : i ∈ T.val) : translationIndexWeight v' i = m := by
    change exteriorTranslationWeight (fun j => (v j).2) (fun j => (v j).1) i = _
    have h := hT i hi
    simp only [translationIndexWeight, exteriorTranslationWeight] at h ⊢
    linarith
  funext j
  exact Prod.ext (translationWeight_left_eq v S hS j) (translationWeight_left_eq v' T h' j)

private theorem translationIndexWeight_bound (v : TranslationTensorIndex n p m) (i : Fin n) :
    -(m : ℝ) ≤ translationIndexWeight v i ∧ translationIndexWeight v i ≤ m := by
  have h₁ := exteriorOccurrences_bounds (fun j => (v j).1.val) i
  have h₂ := exteriorOccurrences_bounds (fun j => (v j).2.val) i
  simp only [translationIndexWeight, exteriorTranslationWeight]
  exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

variable (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)

local notation "E" => glRealPairedLieMatrix σ hσ
local notation "ρ" => HarishChandraPair.ModuleRep.lieAction (realTranslationTensorPair n p m σ hσ)
local notation "V" => (TranslationTensorIndex n p m → ℂ)

private theorem translationDiagonal_coordinate (z : Fin n → ℂ) (x : V)
    (v : TranslationTensorIndex n p m) :
    ρ (translationDiagonalLie σ hσ z) x v = translationWeightForm v z * x v := by
  classical
  let b := Pi.basisFun ℂ (TranslationTensorIndex n p m)
  let A : V →ₗ[ℂ] V := ρ (translationDiagonalLie σ hσ z)
  let f : V →ₗ[ℂ] ℂ := LinearMap.proj v
  have h : f.comp A = translationWeightForm v z • f := by
    apply b.ext
    intro j
    have hb : b j = translationCoordinates n p m (translationTensorBasis n p m j) := by
      ext a
      simp [b, translationCoordinates, Pi.single_apply, eq_comm]
    have hj : A (b j) = translationWeightForm j z • b j := by
      rw [hb]
      exact realSegmentTranslationDiagonal n p m σ hσ z j
    change (A (b j)) v = translationWeightForm v z * b j v
    rw [hj]
    by_cases hjv : v = j
    · subst j
      rfl
    · simp [b, hjv]
  exact LinearMap.congr_fun h x

private theorem translationWeightForm_single (v : TranslationTensorIndex n p m) (a : Fin n) :
    translationWeightForm v (Pi.single a 1) = translationIndexWeight v a := by
  change (∑ i, (translationIndexWeight v i : ℂ) * Pi.single (M := fun _ => ℂ) a 1 i) = _
  rw [Fintype.sum_eq_single a]
  · simp
  · intro j hj
    simp [hj]

private theorem lie_diagonal_matrixSingle (z : Fin n → ℂ) (i j : Fin n) :
    ⁅Matrix.diagonal z, Matrix.single i j (1 : ℂ)⁆ =
      (z i - z j) • Matrix.single i j (1 : ℂ) := by
  rw [Ring.lie_def]
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst a
    subst b
    simp [Matrix.mul_diagonal]
  all_goals simp [Matrix.diagonal_mul, Matrix.mul_diagonal, ha, hb]
  exact Matrix.diagonal_apply_ne _ (Ne.symm ha)

private theorem translationRoot_weight (i j : Fin n)
    (u v : TranslationTensorIndex n p m)
    (hv : (ρ ((E).symm (Matrix.single i j (1 : ℂ)))
      (translationCoordinates n p m (translationTensorBasis n p m u))) v ≠ 0) :
    ∀ a, translationIndexWeight v a = translationIndexWeight u a +
      (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
  intro a
  let z : Fin n → ℂ := Pi.single a 1
  let d := translationDiagonalLie σ hσ z
  let X := (E).symm (Matrix.single i j (1 : ℂ))
  let x := translationCoordinates n p m (translationTensorBasis n p m u)
  let y := ρ X x
  have hDX : ⁅d, X⁆ = (z i - z j) • X := by
    change ⁅(E).symm (Matrix.diagonal z), X⁆ = _
    rw [← LieEquiv.map_lie, lie_diagonal_matrixSingle, map_smul]
  have hh : ρ d y - ρ X (ρ d x) = (z i - z j) • y := by
    have h₁ := LinearMap.congr_fun ((ρ).map_lie d X) x
    rw [hDX, map_smul, LinearMap.smul_apply, Ring.lie_def, LinearMap.sub_apply] at h₁
    exact h₁.symm
  have hx : ρ d x = translationWeightForm u z • x :=
    realSegmentTranslationDiagonal n p m σ hσ z u
  rw [hx, map_smul] at hh
  have h := congrFun hh v
  change ρ d y v - translationWeightForm u z * y v = (z i - z j) * y v at h
  rw [translationDiagonal_coordinate σ hσ z y v, ← sub_mul] at h
  have hs := mul_right_cancel₀ hv h
  change translationWeightForm v (Pi.single a 1) - translationWeightForm u (Pi.single a 1) =
    Pi.single (M := fun _ => ℂ) a 1 i - Pi.single (M := fun _ => ℂ) a 1 j at hs
  rw [translationWeightForm_single, translationWeightForm_single] at hs
  have hr := congrArg Complex.re hs
  simp only [Complex.sub_re, Complex.ofReal_re, Pi.single_apply, apply_ite Complex.re,
    Complex.one_re, Complex.zero_re] at hr
  have hi : (i = a) = (a = i) := propext eq_comm
  have hj : (j = a) = (a = j) := propext eq_comm
  simp only [hi, hj] at hr
  linarith

private theorem translationExtremal_root_eq_zero (S T : TranslationSubset n p)
    (hST : Disjoint S.val T.val) (i j : Fin n) (hij : i ≠ j)
    (hgrade : translationExtremalGrade S T j ≤ translationExtremalGrade S T i) :
    ρ ((E).symm (Matrix.single i j (1 : ℂ))) (translationExtremalVector m S T) = 0 := by
  ext v
  change (ρ ((E).symm (Matrix.single i j (1 : ℂ))) (translationExtremalVector m S T)) v = 0
  by_contra hv
  let u : TranslationTensorIndex n p m := fun _ => (S, T)
  have hWeight := translationRoot_weight σ hσ i j u v hv
  have hiS : i ∉ S.val := by
    intro hi
    have h := hWeight i
    rw [extremalWeight_left S T hST hi, ite_eq_left rfl, ite_eq_right hij, sub_zero] at h
    linarith [(translationIndexWeight_bound v i).2]
  have hjT : j ∉ T.val := by
    intro hj
    have h := hWeight j
    rw [extremalWeight_right S T hST hj, ite_eq_right hij.symm, ite_eq_left rfl, add_zero] at h
    linarith [(translationIndexWeight_bound v j).1]
  have hjS : j ∉ S.val := by
    intro hj
    simp only [translationExtremalGrade, hj, hiS, ite_true, ite_false] at hgrade
    split at hgrade <;> omega
  have hiT : i ∉ T.val := by
    intro hi
    simp [translationExtremalGrade, hiS, hjS, hjT, hi] at hgrade
  have hvS (a : Fin n) (ha : a ∈ S.val) : translationIndexWeight v a = m := by
    have hai : a ≠ i := fun h => hiS (h ▸ ha)
    have haj : a ≠ j := fun h => hjS (h ▸ ha)
    simpa [hai, haj, extremalWeight_left S T hST ha, u] using hWeight a
  have hvT (a : Fin n) (ha : a ∈ T.val) : translationIndexWeight v a = -(m : ℝ) := by
    have hai : a ≠ i := fun h => hiT (h ▸ ha)
    have haj : a ≠ j := fun h => hjT (h ▸ ha)
    simpa [hai, haj, extremalWeight_right S T hST ha, u] using hWeight a
  have hvu : v = u := translationIndex_eq_of_saturated S T v hvS hvT
  have h := hWeight i
  rw [hvu, ite_eq_left rfl, ite_eq_right hij, sub_zero] at h
  linarith

/-- The extremal vector is a highest vector for the three-block parabolic.
Every allowed off-diagonal matrix unit acts by zero, and diagonal elements
act by the difference of the traces on the two exterior subsets. -/
def RealSegmentTranslationParabolicLineStatement : Prop :=
  ∀ (n p m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    (S T : TranslationSubset n p), Disjoint S.val T.val →
    ∀ X : (glReal n).complexLieAlgebra,
      (∀ i j, (glRealPairedLieMatrix σ hσ X) i j ≠ 0 →
        translationExtremalGrade S T j ≤ translationExtremalGrade S T i) →
      (realTranslationTensorPair n p m σ hσ).lieAction X (translationExtremalVector m S T) =
        ((m : ℂ) * ((∑ i ∈ S.val, glRealPairedLieMatrix σ hσ X i i) -
          (∑ i ∈ T.val, glRealPairedLieMatrix σ hσ X i i))) • translationExtremalVector m S T

theorem realSegmentTranslationParabolicLine : RealSegmentTranslationParabolicLineStatement := by
  intro n p m σ hσ S T hST X hX
  let e := glRealPairedLieMatrix σ hσ
  let d := (realTranslationTensorPair n p m σ hσ).lieAction
  let M := e X
  let x := translationExtremalVector m S T
  let act : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (TranslationTensorIndex n p m → ℂ) :=
    (LinearMap.applyₗ (R := ℂ) x).comp (d.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
  have hM : act M = d X x := by
    change d (e.symm (e X)) x = _
    rw [LieEquiv.symm_apply_apply]
  have hdiag : (∑ i, Matrix.single i i (M i i)) = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.single_apply, Matrix.sum_apply]
    · simp only [Matrix.single_apply, Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij]
      exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun h => hij (h.1.symm.trans h.2))
  have htrace : act M = act (Matrix.diagonal (fun i => M i i)) := calc
    _ = ∑ i, ∑ j, act (Matrix.single i j (M i j)) := by
      simp only [← map_sum]
      exact congrArg act (Matrix.sum_sum_single M).symm
    _ = ∑ i, act (Matrix.single i i (M i i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_eq_single i]
      intro j hj
      by_cases h : M i j = 0
      · simp [h]
      · rw [show Matrix.single i j (M i j) = (M i j) • Matrix.single i j (1 : ℂ) by
          simp [Matrix.smul_single, smul_eq_mul], map_smul]
        change (M i j) • (d (e.symm (Matrix.single i j (1 : ℂ))) x) = _
        rw [translationExtremal_root_eq_zero σ hσ S T hST i j hj.symm (hX i j h), smul_zero]
    _ = _ := by rw [← map_sum, hdiag]
  rw [← hM, htrace]
  let u : TranslationTensorIndex n p m := fun _ => (S, T)
  change d (translationDiagonalLie σ hσ (fun i => M i i)) x = _
  rw [show d (translationDiagonalLie σ hσ (fun i => M i i)) x =
      translationWeightForm u (fun i => M i i) • x from
    realSegmentTranslationDiagonal n p m σ hσ _ u]
  congr 1
  simp only [translationWeightForm, LinearMap.coe_mk, AddHom.coe_mk]
  have hw (i : Fin n) : (translationIndexWeight u i : ℂ) =
      (if i ∈ S.val then (m : ℂ) else 0) - if i ∈ T.val then (m : ℂ) else 0 := by
    by_cases hS : i ∈ S.val <;> by_cases hT : i ∈ T.val <;>
      simp [u, translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences, hS, hT]
  change (∑ i, (translationIndexWeight u i : ℂ) * M i i) = _
  simp only [hw, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_sub, Finset.mul_sum]
  rfl

#check RealSegmentTranslationParabolicLineStatement

end Langlands.NormalizedIntertwining.Archimedean
