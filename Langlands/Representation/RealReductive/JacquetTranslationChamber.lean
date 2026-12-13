import Langlands.Representation.RealReductive.JacquetModuleSplitCartan
import Langlands.Representation.RealReductive.ParabolicRootComparison

/-! # The chamber through a parabolic regular element -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.JacquetTranslation

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCentralRadical
open LieModule (weightSpace mem_weightSpace)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => R.complexLieAlgebra

/-- The complexified split element in the ambient Lie algebra. -/
def splitElement (a : P.splitPart) : L :=
  (1 : ℂ) ⊗ₜ[ℝ] (⟨(a : A), P.splitPart_le a.2⟩ : R.lieAlgebra)

theorem split_commutes (a : P.splitPart) (x : L) (hx : ⁅P.regularComplex, x⁆ = 0) :
    ⁅x, splitElement P a⁆ = 0 := by
  have hmem : x ∈ LinearMap.range P.complexLeviInclusion.toLinearMap := by
    rw [P.complexLeviInclusion_range]
    exact hx
  obtain ⟨z, rfl⟩ := hmem
  change ⁅P.complexLeviInclusion z, splitElement P a⁆ = 0
  clear hx
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    have he : ⁅P.leviInclusion y, (⟨(a : A), P.splitPart_le a.2⟩ : R.lieAlgebra)⁆ = 0 := by
      apply Subtype.ext
      exact sub_eq_zero.mpr ((P.mem_leviLie.mp y.prop).2 _ a.prop).eq
    rw [ParabolicPair.complexLeviInclusion, baseChangeHom_tmul, splitElement,
      LieAlgebra.ExtendScalars.bracket_tmul, he, TensorProduct.tmul_zero]
  | add z z' hz hz' =>
    rw [map_add, add_lie, hz, hz', add_zero]

variable {H : LieSubalgebra ℂ R.complexLieAlgebra} (hC : IsSplitCartan H) (C : WeightBasis H)
  (H₀ : H) (h₀ : (H₀ : R.complexLieAlgebra) = P.regularComplex) {Y : H} (hY : IsRealRegular H Y)
  (hdom : ∀ χ : H → ℂ, LieModule.weightSpace R.complexLieAlgebra χ ≠ ⊥ → 0 < (χ Y).re → 0 ≤ (χ H₀).re)

include hC h₀ in
theorem split_mem (a : P.splitPart) : splitElement P a ∈ H := by
  change splitElement P a ∈ H.toSubmodule
  rw [← hC.weightSpace_zero]
  apply (LieModule.mem_weightSpace _ _).mpr
  intro h
  rw [Pi.zero_apply, zero_smul]
  apply split_commutes
  rw [← h₀]
  exact congrArg Subtype.val (hC.isLieAbelian.trivial H₀ h)

include h₀ in
theorem nilradical_span :
    P.complexNilradical.toSubmodule = Submodule.span ℂ (C.b '' {i | 0 < (C.w i H₀).re}) := by
  apply P.complexNilradical_eq_span_positive C.b (fun i => (C.w i H₀).re)
  intro i
  have h : ⁅(H₀ : L), C.b i⁆ = C.w i H₀ • C.b i := (LieModule.mem_weightSpace _ _).mp (C.mem i) H₀
  rw [h₀] at h
  rw [← P.regularComplexAdjoint_eigenvalue_isReal (C.b.ne_zero i) h]
  exact h

include hC hY hdom in
theorem regular_positive (i : Fin C.n) (hi : 0 < (C.w i H₀).re) : 0 < (C.w i Y).re := by
  have hn := C.ne_zero_of_re_ne_zero hi.ne'
  have hne := (C.isRealRegular_iff Y).mp hY i hn
  by_contra! h
  obtain ⟨j, hj⟩ := C.exists_neg hC i hn
  have hneg : 0 < (C.w j Y).re := by
    rw [hj, LinearMap.neg_apply, Complex.neg_re]
    exact neg_pos.mpr (h.lt_of_ne hne)
  have hh := hdom _ (C.weightSpace_ne_bot j) hneg
  rw [hj, LinearMap.neg_apply, Complex.neg_re] at hh
  linarith

include hC h₀ hY hdom C in
theorem nilradical_le_positive : P.complexNilradical.toSubmodule ≤ positiveRootSubmodule H Y := by
  rw [nilradical_span P C H₀ h₀, positiveRootSubmodule_eq_span C.b (fun i => ⇑(C.w i)) C.mem]
  exact Submodule.span_mono (Set.image_mono fun i hi => regular_positive hC C H₀ hY hdom i hi)

include hC h₀ hY hdom in
theorem rho_split (a : P.splitPart) (D : H) (hD : (D : L) = splitElement P a) :
    C.rho Y D = (P.rho a : ℂ) := by
  classical
  let S := Finset.univ.filter fun i => 0 < (C.w i H₀).re
  have hN : P.complexNilradical.toSubmodule = Submodule.span ℂ (C.b '' ↑S) := by
    simpa [S] using nilradical_span P C H₀ h₀
  have hsum : C.rho Y D = (2 : ℂ)⁻¹ * ∑ i ∈ S, C.w i D := by
    rw [WeightBasis.rho, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
    congr 1
    symm
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, regular_positive hC C H₀ hY hdom i
        (Finset.mem_filter.mp hi).2⟩
    intro i hi hnot
    have hle : (C.w i H₀).re ≤ 0 := le_of_not_gt fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have he := hle.antisymm (hdom _ (C.weightSpace_ne_bot i) (Finset.mem_filter.mp hi).2)
    have h : ⁅(H₀ : L), C.b i⁆ = C.w i H₀ • C.b i := (LieModule.mem_weightSpace _ _).mp (C.mem i) H₀
    rw [h₀] at h
    have hz := P.regularComplexAdjoint_eigenvalue_isReal (C.b.ne_zero i) h
    rw [he, Complex.ofReal_zero] at hz
    rw [hz, zero_smul] at h
    have hh : ⁅(D : L), C.b i⁆ = C.w i D • C.b i := (LieModule.mem_weightSpace _ _).mp (C.mem i) D
    rw [hD, ← lie_skew, split_commutes P a _ h, neg_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_right (C.b.ne_zero i)
  let t := (1 : ℂ) ⊗ₜ[ℝ] P.splitLeviInclusion a
  let T := LieAlgebra.ad ℂ L (P.complexLeviInclusion t)
  have ht (i : Fin C.n) : T (C.b i) = C.w i D • C.b i := by
    have h : P.complexLeviInclusion t = (D : L) := by
      unfold t
      rw [hD, ParabolicPair.complexLeviInclusion, baseChangeHom_tmul]; rfl
    unfold T
    rw [h, LieAlgebra.ad_apply]
    exact (LieModule.mem_weightSpace _ _).mp (C.mem i) D
  have hm : Set.MapsTo T P.complexNilradical.toSubmodule P.complexNilradical.toSubmodule := by
    change P.complexNilradical.toSubmodule ≤ P.complexNilradical.toSubmodule.comap T
    rw [hN, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change T (C.b i) ∈ Submodule.span ℂ (C.b '' ↑S)
    rw [ht]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have htr := P.two_mul_leviEvaluationShift_zero_eq_trace t hm
  change 2 * P.leviEvaluationShift 0 t = LinearMap.trace ℂ _ (T.restrict hm) at htr
  rw [trace_restrict_span_eigen C.b (fun i => C.w i D) T ht S hN hm] at htr
  rw [hsum, ← htr]
  simp [t, P.leviEvaluationShift_tmul]
  rfl

end Langlands.RealReductive.JacquetTranslation
