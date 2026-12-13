import Langlands.Representation.RealReductive.CartanWaveCompactPairing
import Langlands.Representation.RealReductive.CasimirMultiplierTestAction

/-! # The test multiplier paired with local Casimir eigenfunctions -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold ComplexConjugate Topology

set_option autoImplicit false

namespace Langlands.RealReductive

namespace CasimirMultiplier

/-- Conjugate the profile while retaining its support bound. -/
def conjugateProfile (α : CasimirMultiplier) : CasimirMultiplier where
  profile := ResolventWave.conjProfile α.profile
  radius := α.radius
  radius_nonneg := α.radius_nonneg
  contDiff_profile := ResolventWave.contDiff_conjProfile α.contDiff_profile
  profile_neg t := by simp only [ResolventWave.conjProfile, α.profile_neg]
  support_profile_subset := by rw [ResolventWave.support_conjProfile]; exact α.support_profile_subset

theorem transform_conjugateProfile (α : CasimirMultiplier) (z : ℂ) :
    α.conjugateProfile.transform (conj z) = conj (α.transform z) := by
  have hs : (conj z ^ (1 / 2 : ℂ)) ^ 2 = (conj (z ^ (1 / 2 : ℂ))) ^ 2 := by
    rw [sq_cpow_half, ← map_pow, sq_cpow_half]
  rw [transform_eq_integral_scalarWave, transform_eq_integral_scalarWave, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change conj (α.profile t) * _ = _
  simp only [scalarWave, map_mul, map_div₀, map_ofNat, map_add, ← Complex.exp_conj,
    Complex.conj_ofReal, map_neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [h]
  · rw [h, neg_neg, add_comm]

end CasimirMultiplier

namespace RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "D₀" => R.smoothTestFunctions
local notation "j" => R.smoothTestToL2 μ
local notation "C" => B.compactCasimirTestAction

variable {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

theorem inner_casimirWaveAverageOnTests_of_local_casimir (hY : B.IsAdaptedBasis Y s)
    (α : CasimirMultiplier) {r : ℝ} (hr : 0 ≤ r) {lam : ℝ}
    {f : D₀} (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (hflam : C f = (lam : ℂ) • f)
    (q : D₀) (z : ℂ)
    (hq : EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      ((conj z • q : D₀) : G → ℂ) (R.cartanTube B (r + (α.radius + 1)))) :
    ⟪j q, j (B.casimirWaveAverageOnTests μ lam α f)⟫_ℂ = α.transform z * ⟪j q, j f⟫_ℂ := by
  have h := B.inner_cartanTestWaveAverage_eq_transform_mul_of_local_casimir μ hY
    α.conjugateProfile hr hf hflam q (conj z) hq
  rw [casimirWaveAverageOnTests, smoothTestToL2_cartanTestWaveAverageOnTests,
    ← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_cartanTestWaveAverage]
  refine (congrArg (starRingEnd ℂ) h).trans ?_
  rw [CasimirMultiplier.transform_conjugateProfile, map_mul, starRingEnd_self_apply, inner_conj_symm]

private def asTest (f : R.biKFiniteTestFunctions) : D₀ := ⟨f, f.2.1⟩

theorem integral_casimirMultiplierTestAction_mul_of_local_casimir (hY : B.IsAdaptedBasis Y s)
    (α : CasimirMultiplier) {r : ℝ} (hr : 0 ≤ r) (f : R.biKFiniteTestFunctions)
    (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (q : D₀) (z : ℂ)
    (hq : EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      ((conj z • q : D₀) : G → ℂ) (R.cartanTube B (r + (α.radius + 1)))) :
    (∫ g, (B.casimirMultiplierTestAction μ α f : G → ℂ) g * conj ((q : G → ℂ) g) ∂μ) =
      α.transform z * ∫ g, (f : G → ℂ) g * conj ((q : G → ℂ) g) ∂μ := by
  obtain ⟨n, lam, ψ, hψ, he⟩ := B.exists_sum_compactCasimirTestEigenspace μ (asTest f) f.2
  have he' : asTest (B.casimirMultiplierTestAction μ α f) =
      ∑ i, B.casimirWaveAverageOnTests μ (lam i) α (ψ i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact B.casimirMultiplierTestAction_eq_sum μ α f lam ψ (fun i => (hψ i).2)
      (congrArg Subtype.val he)
  suffices ⟪j q, j (asTest (B.casimirMultiplierTestAction μ α f))⟫_ℂ =
      α.transform z * ⟪j q, j (asTest f)⟫_ℂ by
    rw [R.inner_smoothTestToL2, R.inner_smoothTestToL2] at this
    exact this
  rw [he', he, map_sum, map_sum, inner_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact B.inner_casimirWaveAverageOnTests_of_local_casimir μ hY α hr
    (B.tsupport_subset_cartanTube_of_mem_compactTestOrbitSpan hr hf (hψ i).1)
    (Module.End.mem_eigenspace_iff.mp (hψ i).2) q z hq

end RealReductiveGroup.CasimirForm
end Langlands.RealReductive
