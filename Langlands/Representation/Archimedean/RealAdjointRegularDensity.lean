import Langlands.Representation.Archimedean.RealAdjointDiscriminantIntegrability
import Langlands.Representation.Archimedean.RealAdjointDistributionUniqueness
import Langlands.HarmonicAnalysis.Distribution.ProductFactorLocalDensity

/-! # Extending regular densities by the adjoint discriminant estimate -/

noncomputable section

open Filter LieAlgebra Module MeasureTheory Polynomial Set TopologicalSpace
open scoped Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [MeasurableSpace L] [BorelSpace L] {A : Opens L} {v : L → ℂ}

/-- The bound is required only at regular arguments, but locally uniformly
around every point of the domain, including the singular points. -/
def HasLocallyBoundedAdjointNormalization (A : Opens L) (v : L → ℂ) : Prop :=
  ∀ x ∈ A, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ realAdjointRegularSet L →
    ‖v y‖ * Real.sqrt (realAdjointDiscriminant y) ≤ C

/-- Comparison with the integrable inverse square root of the discriminant. -/
theorem locallyIntegrableOn_of_boundedAdjointNormalization
    (hr : radical ℝ L = LieAlgebra.center ℝ L) (μ : Measure L) [μ.IsAddHaarMeasure]
    (hm : Measurable v) (hz : ∀ y ∉ realAdjointRegularSet L, v y = 0)
    (hb : HasLocallyBoundedAdjointNormalization A v) : LocallyIntegrableOn v A μ := by
  intro x hx
  rw [A.isOpen.nhdsWithin_eq hx]
  obtain ⟨C, hC⟩ := hb x hx
  obtain ⟨U, hU, hUx, h⟩ := eventually_nhds_iff.mp hC
  obtain ⟨s, hs, hi⟩ := locallyIntegrable_inverseSqrtRealAdjointDiscriminant hr μ x
  refine ⟨U ∩ s, inter_mem (hUx.mem_nhds h) hs, ?_⟩
  have hi' : IntegrableOn inverseSqrtRealAdjointDiscriminant (U ∩ s) μ :=
    hi.mono_set inter_subset_right
  refine (Integrable.const_mul hi' C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (ae_restrict_mem (μ := μ) hUx.measurableSet)] with y hy
  by_cases hreg : y ∈ realAdjointRegularSet L
  · have hpos := Real.sqrt_pos.mpr (lt_of_le_of_ne (realAdjointDiscriminant_nonneg y)
      (Ne.symm ((realAdjointDiscriminant_ne_zero_iff y).mpr hreg)))
    change ‖v y‖ ≤ C * (Real.sqrt (realAdjointDiscriminant y))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hU y hy hreg
  · have hd : realAdjointDiscriminant y = 0 :=
      not_ne_iff.mp (fun h => hreg ((realAdjointDiscriminant_ne_zero_iff y).mp h))
    simp [hz y hreg, inverseSqrtRealAdjointDiscriminant, hd]

/-- Equality on regular tests determines the distribution on the entire domain
when the integrable extension satisfies the same invariant polynomial equation. -/
theorem isLocallyIntegrableRealTestDensity_of_regularRestriction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : radical ℝ L = LieAlgebra.center ℝ L) (μ : Measure L) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (b : Basis ι ℝ L) {p : ℂ[X]} (hp : p ≠ 0)
    {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (hpoly : IsBilinFormLaplacianPolynomialAnnihilator B hnd b T p)
    (hm : Measurable v) (hz : ∀ y ∉ realAdjointRegularSet L, v y = 0)
    (hb : HasLocallyBoundedAdjointNormalization A v)
    (hreg : ∀ f : 𝓓(A, ℝ), tsupport (f : L → ℝ) ⊆ realAdjointRegularSet L →
      T f = ∫ y, (f y : ℂ) * v y ∂μ)
    (hv : IsInvariantUnderLinearFields continuousRealLieAdjoint (Distribution.ofFun A v μ ⊤))
    (hvpoly : IsBilinFormLaplacianPolynomialAnnihilator B hnd b
      (Distribution.ofFun A v μ ⊤) p) : IsLocallyIntegrableRealTestDensity μ T A v := by
  have hi := locallyIntegrableOn_of_boundedAdjointNormalization hr μ hm hz hb
  let S := Distribution.ofFun A v μ ⊤
  have he (f : 𝓓(A, ℝ)) : S f = ∫ y, (f y : ℂ) * v y ∂μ := by
    simp only [S, Distribution.ofFun_apply hi, Complex.real_smul]
  have heq : T = S := by
    apply sub_eq_zero.mp
    apply realAdjointDistribution_eq_zero_of_vanishingOn_regular hr B hB hnd hSymm b _ _ hp
    · unfold IsBilinFormLaplacianPolynomialAnnihilator at *
      rw [map_sub, hpoly, hvpoly, sub_zero]
    · intro x
      apply DFunLike.ext
      intro f
      change T _ - S _ = 0
      exact sub_eq_zero.mpr ((DFunLike.congr_fun (hT x) f).trans
        (DFunLike.congr_fun (hv x) f).symm)
    · intro f hf
      exact sub_eq_zero.mpr ((hreg f hf).trans (he f).symm)
  exact ⟨hm, hi, fun f _ => heq ▸ he f⟩

end Langlands.Archimedean
