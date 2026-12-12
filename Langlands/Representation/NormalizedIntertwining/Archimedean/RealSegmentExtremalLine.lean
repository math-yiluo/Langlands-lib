import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationTensor
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! # The extremal line in the real segment translation tensor -/

set_option autoImplicit false

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Module
open private exteriorOccurrences exteriorOccurrences_bounds from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints

variable {n p m : ℕ}

/-- The diagonal weight of a translation tensor basis vector. -/
def translationIndexWeight (v : TranslationTensorIndex n p m) : Fin n → ℝ :=
  exteriorTranslationWeight (fun j => (v j).1.val) (fun j => (v j).2.val)

private def translationWeightPairing (w : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * z i

/-- The simultaneous eigenspace of the indicated weight for all diagonal flows. -/
def translationTensorWeightSpace (n p m : ℕ) (w : Fin n → ℝ) :
    Submodule ℂ (TranslationTensor n p m) :=
  ⨅ (z : Fin n → ℂ) (t : ℝ),
    LinearMap.eqLocus (translationTensorRep n p m (translationDiagonalFlow z t))
      (Complex.exp ((t : ℂ) * translationWeightPairing w z) •
        (LinearMap.id : Module.End ℂ (TranslationTensor n p m)))

private theorem mem_translationTensorWeightSpace {w : Fin n → ℝ} {x : TranslationTensor n p m} :
    x ∈ translationTensorWeightSpace n p m w ↔
      ∀ (z : Fin n → ℂ) (t : ℝ),
        translationTensorRep n p m (translationDiagonalFlow z t) x =
          Complex.exp ((t : ℂ) * translationWeightPairing w z) • x := by
  simp [translationTensorWeightSpace, LinearMap.mem_eqLocus]

private theorem translationTensorBasis_mem_weightSpace (v : TranslationTensorIndex n p m) :
    translationTensorBasis n p m v ∈ translationTensorWeightSpace n p m (translationIndexWeight v) :=
  mem_translationTensorWeightSpace.mpr (realSegmentTranslationTensor n p m v)

private theorem translationWeight_left_eq (v : TranslationTensorIndex n p m) (S : TranslationSubset n p)
    (h : ∀ i ∈ S.val, translationIndexWeight v i = m) :
    ∀ j, (v j).1 = S := by
  intro j
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [S.property, (v j).1.property])
  intro i hi
  by_contra hn
  let U (k : Fin m) := (v k).1.val
  let V (k : Fin m) := (v k).2.val
  have hlt : exteriorOccurrences U i < m := by
    change (∑ k, if i ∈ U k then (1 : ℝ) else 0) < m
    calc
      _ < ∑ _ : Fin m, (1 : ℝ) := Finset.sum_lt_sum (fun k _ => by split <;> norm_num)
        ⟨j, Finset.mem_univ _, by simp [U, hn]⟩
      _ = _ := by simp
  have hV := (exteriorOccurrences_bounds V i).1
  have h' : exteriorOccurrences U i - exteriorOccurrences V i = m := h i hi
  linarith

private theorem translationWeight_unique (S T : TranslationSubset n p) (hST : Disjoint S.val T.val)
    (v : TranslationTensorIndex n p m)
    (hv : translationIndexWeight v = translationIndexWeight (fun _ => (S, T) : TranslationTensorIndex n p m)) :
    v = fun _ => (S, T) := by
  have hS (i : Fin n) (hi : i ∈ S.val) : translationIndexWeight v i = m := by
    rw [hv]
    have hn : i ∉ T.val := fun h => Finset.disjoint_left.mp hST hi h
    simp [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences, hi, hn]
  have hT (i : Fin n) (hi : i ∈ T.val) : translationIndexWeight v i = -(m : ℝ) := by
    rw [hv]
    have hn : i ∉ S.val := fun h => Finset.disjoint_left.mp hST h hi
    simp [translationIndexWeight, exteriorTranslationWeight, exteriorOccurrences, hi, hn]
  let v' : TranslationTensorIndex n p m := fun j => (v j).swap
  have h' (i : Fin n) (hi : i ∈ T.val) : translationIndexWeight v' i = m := by
    have h := hT i hi
    change translationIndexWeight v' i = _
    have hNeg : translationIndexWeight v' i = -translationIndexWeight v i := by
      simp [v', translationIndexWeight, exteriorTranslationWeight]
    rw [hNeg, h, neg_neg]
  funext j
  exact Prod.ext (translationWeight_left_eq v S hS j) (translationWeight_left_eq v' T h' j)

private theorem translationTensorRep_coordinate (v : TranslationTensorIndex n p m)
    (x : TranslationTensor n p m) (z : Fin n → ℂ) (t : ℝ) :
    (translationTensorBasis n p m).repr
        (translationTensorRep n p m (translationDiagonalFlow z t) x) v =
      Complex.exp ((t : ℂ) * translationWeightPairing (translationIndexWeight v) z) *
        (translationTensorBasis n p m).repr x v := by
  let b := translationTensorBasis n p m
  let A := translationTensorRep n p m (translationDiagonalFlow z t)
  let χ (j : TranslationTensorIndex n p m) :=
    Complex.exp ((t : ℂ) * translationWeightPairing (translationIndexWeight j) z)
  have h : (b.coord v).comp A = χ v • b.coord v := by
    apply b.ext
    intro j
    have hj : A (b j) = χ j • b j :=
      mem_translationTensorWeightSpace.mp (translationTensorBasis_mem_weightSpace j) z t
    rw [LinearMap.comp_apply, hj, map_smul, LinearMap.smul_apply]
    by_cases h : j = v
    · subst j
      rfl
    · simp [Basis.coord_apply, h]
  exact LinearMap.congr_fun h x

private theorem translationTensor_coordinate_eq_zero {w : Fin n → ℝ} {x : TranslationTensor n p m}
    (hx : x ∈ translationTensorWeightSpace n p m w) (v : TranslationTensorIndex n p m)
    (h : translationIndexWeight v ≠ w) :
    (translationTensorBasis n p m).repr x v = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, translationIndexWeight v i ≠ w i := by
    by_contra! hAll
    exact h (funext hAll)
  let z : Fin n → ℂ := Pi.single i 1
  have pairing (u : Fin n → ℝ) : translationWeightPairing u z = (u i : ℂ) := by
    simp [translationWeightPairing, z, Pi.single_apply, Finset.sum_ite_eq', mul_ite]
  let b := translationTensorBasis n p m
  have hCoord := translationTensorRep_coordinate v x z 1
  rw [mem_translationTensorWeightSpace.mp hx z 1, map_smul, Finsupp.smul_apply, smul_eq_mul,
    pairing, pairing, Complex.ofReal_one, one_mul, one_mul] at hCoord
  have hne : Complex.exp (w i : ℂ) ≠ Complex.exp (translationIndexWeight v i : ℂ) := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    rw [Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hRe
    exact hi (Real.exp_injective hRe).symm
  change _ * b.repr x v = _ * b.repr x v at hCoord
  have hz : (Complex.exp (w i : ℂ) - Complex.exp (translationIndexWeight v i : ℂ)) *
      b.repr x v = 0 := by rw [sub_mul, hCoord, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- For disjoint positive and negative subsets of equal size, the extremal weight
space is the line of the tensor using those same two subsets in every factor. -/
def RealSegmentExtremalLineStatement : Prop :=
  ∀ (n p m : ℕ) (S T : TranslationSubset n p), Disjoint S.val T.val →
    let v : TranslationTensorIndex n p m := fun _ => (S, T)
    translationTensorWeightSpace n p m (translationIndexWeight v) =
      ℂ ∙ translationTensorBasis n p m v

theorem realSegmentExtremalLine : RealSegmentExtremalLineStatement := by
  intro n p m S T hST v
  let b := translationTensorBasis n p m
  apply le_antisymm
  · intro x hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨b.repr x v, (b.ext_elem_iff).mpr ?_⟩
    intro j
    change b.repr (b.repr x v • b v) j = b.repr x j
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self_apply]
    by_cases h : j = v
    · subst j
      simp
    · have hne : translationIndexWeight j ≠ translationIndexWeight v :=
        fun hEq => h (translationWeight_unique S T hST j hEq)
      have hzero : b.repr x j = 0 := translationTensor_coordinate_eq_zero hx j hne
      simp [Ne.symm h, hzero]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (translationTensorBasis_mem_weightSpace v)

#check RealSegmentExtremalLineStatement

end Langlands.NormalizedIntertwining.Archimedean
