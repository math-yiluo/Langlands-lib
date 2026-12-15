import Langlands.Representation.RealReductive.VoganThetaRoots

/-! # The trace on the noncompact part of the nilradical -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCharacterData

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)

local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "U" => γ.thetaParabolic.ambientNilradical
local notation "V" => γ.thetaParabolic.noncompactNilradical
local notation "B" => R.complexLieAlgebra

theorem theta_mem_nilradical (Y : B) (hY : Y ∈ U) : R.complexLieCartan Y ∈ U := by
  have he : U ≤ (U).comap R.complexLieCartan.toLinearEquiv.toLinearMap := by
    rw [γ.thetaParabolic_hasRootGeometry.2.2.2]
    refine iSup_le fun α => iSup_le fun hα x hx => ?_
    have hm := γ.thetaWeight_mem_nilRoots ⟨α,γ.mem_nilRoots.mpr hα⟩
    exact (le_iSup₂_of_le (γ.cartan.thetaWeight α) (γ.mem_nilRoots.mp hm) le_rfl :
      γ.cartan.rootSpace (γ.cartan.thetaWeight α) ≤ ⨆ β, ⨆ (_ : γ.cartan.IsParabolicRoot γ.weight β),
        γ.cartan.rootSpace β) (VoganCartan.theta_mem_rootSpace hx)
  exact he hY

/-- Projection from the nilradical onto its noncompact summand. -/
def noncompactProjection : (U) →ₗ[ℂ] (V) :=
  ((2 : ℂ)⁻¹ • ((U).subtype - R.complexLieCartan.toLinearEquiv.toLinearMap.comp
    (U).subtype)).codRestrict (V) fun Y => by
    change (2 : ℂ)⁻¹ • (Y.val - R.complexLieCartan Y) ∈ V
    apply Submodule.smul_mem
    refine ⟨(U).sub_mem Y.2 (γ.theta_mem_nilradical Y Y.2), LinearMap.mem_ker.mpr ?_⟩
    change R.complexLieCartan (Y.val - R.complexLieCartan Y) + (Y.val - R.complexLieCartan Y) = 0
    rw [map_sub,R.complexLieCartan_involutive Y]
    abel

/-- Inclusion of the noncompact summand in the nilradical. -/
def noncompactInclusion : (V) →ₗ[ℂ] (U) := Submodule.inclusion inf_le_left

theorem noncompactProjection_inclusion (X : V) :
    γ.noncompactProjection (γ.noncompactInclusion X) = X := by
  have he : R.complexLieCartan X + X.val = 0 := LinearMap.mem_ker.mp X.2.2
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • (X.val - R.complexLieCartan X) = X.val
  rw [eq_neg_of_add_eq_zero_left he, sub_neg_eq_add, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem trace_projected (f : Module.End ℂ (V)) :
    LinearMap.trace ℂ (V) f = LinearMap.trace ℂ (U)
      (γ.noncompactInclusion.comp (f.comp γ.noncompactProjection)) := by
  rw [LinearMap.trace_comp_comm']
  congr 1
  exact LinearMap.ext fun X => (congrArg f (γ.noncompactProjection_inclusion X)).symm

private theorem theta_other (b : Module.Basis γ.nilRoots ℂ (U))
    (hb : ∀ α : γ.nilRoots, (b α : B) ∈ γ.cartan.rootSpace α)
    (α : γ.nilRoots) (hn : ¬ γ.cartan.IsImaginaryRoot α) :
    ∃ (β : γ.nilRoots) (c : ℂ), α ≠ β ∧ R.complexLieCartan (b α) = c • (b β : B) := by
  let β : γ.nilRoots := ⟨γ.cartan.thetaWeight α, γ.thetaWeight_mem_nilRoots α⟩
  have hne : α ≠ β := fun he => hn ((γ.mem_nilRoots.mp α.property).1.thetaWeight_eq_iff.mp
    (congrArg Subtype.val he.symm))
  let Y : γ.cartan.rootSpace β := ⟨_,hb β⟩
  have hy : Y ≠ 0 := fun he => b.ne_zero β (Subtype.ext (congrArg (fun x : γ.cartan.rootSpace β => x.val) he))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' Y hy).mp
    (γ.mem_nilRoots.mp β.property).1.finrank_eq_one ⟨_,VoganCartan.theta_mem_rootSpace (hb α)⟩
  exact ⟨β,c,hne,congrArg Subtype.val hc.symm⟩

open scoped Classical in
private theorem noncompact_diagonal (X : γ.cartan.complexLie)
    (f : Module.End ℂ (V)) (hf : ∀ y : V, (f y : B) = ⁅(X : B),y.val⁆)
    (b : Module.Basis γ.nilRoots ℂ (U)) (hb : ∀ α : γ.nilRoots, (b α : B) ∈ γ.cartan.rootSpace α)
    (α : γ.nilRoots) :
    b.repr (γ.noncompactInclusion (f (γ.noncompactProjection (b α)))) α =
      (2 : ℂ)⁻¹ * α.val X +
      (2 : ℂ)⁻¹ * (if γ.cartan.IsPositiveImaginaryRoot γ.weight α then α.val X else 0) -
      (if γ.cartan.IsPositiveImaginaryRoot γ.weight α ∧ γ.cartan.IsCompactImaginaryRoot α
        then α.val X else 0) := by
  let y : U := ⟨R.complexLieCartan (b α), γ.theta_mem_nilradical _ (b α).2⟩
  have he : γ.noncompactInclusion (f (γ.noncompactProjection (b α))) =
      (2 : ℂ)⁻¹ • (α.val X • b α - (γ.cartan.thetaWeight α X) • y) := by
    apply Subtype.ext
    change (f (γ.noncompactProjection (b α)) : B) = _
    rw [hf]
    change ⁅(X : B), (2 : ℂ)⁻¹ • ((b α : B) - R.complexLieCartan (b α))⁆ = _
    rw [lie_smul (R := ℂ) (2 : ℂ)⁻¹ (X : B), lie_sub, hb α X, VoganCartan.theta_mem_rootSpace (hb α) X]
    rfl
  rw [he,γ.positiveImaginary_iff]
  by_cases hi : γ.cartan.IsImaginaryRoot α
  · rw [(γ.mem_nilRoots.mp α.property).1.thetaWeight_eq_iff.mpr hi]
    by_cases hc : γ.cartan.IsCompactImaginaryRoot α
    · have hy : y = b α := Subtype.ext (R.mem_kAlgebra_iff_complexLieCartan.mp (hc.2 (hb α)))
      simp [hy,hi,hc,α.property]
      ring
    · have hy : y = -b α := Subtype.ext (hi.theta_neg hc (hb α))
      simp [hy,hi,hc,α.property]
  · obtain ⟨β,c,hne,hc⟩ := γ.theta_other b hb α hi
    have hy : y = c • b β := Subtype.ext hc
    simp [hy,hi,hne]

/-- The trace on the noncompact summand gives exactly the shift from the differential
of the original character to the inducing differential. -/
theorem trace_noncompact (X : γ.cartan.complexLie) (f : Module.End ℂ (V))
    (hf : ∀ y : V, (f y : B) = ⁅(X : B),y.val⁆) :
    LinearMap.trace ℂ (V) f = γ.cartan.rhoParabolic γ.weight X +
      γ.cartan.rhoImaginary γ.weight X - 2 * γ.cartan.rhoCompactImaginary γ.weight X := by
  classical
  obtain ⟨b,hb⟩ := γ.exists_nilBasis
  have hi (α : W) (h : γ.cartan.IsPositiveImaginaryRoot γ.weight α) :=
    γ.mem_nilRoots.mp ((γ.positiveImaginary_iff α).mp h).2
  unfold VoganCartan.rhoImaginary VoganCartan.rhoCompactImaginary
  rw [γ.trace_projected,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,
    γ.rhoParabolic_apply, γ.nil_halfSum _ hi, γ.nil_halfSum _ (fun α h => hi α h.1),
    ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact γ.noncompact_diagonal X f hf b hb α

end Langlands.RealReductive.VoganCharacterData
