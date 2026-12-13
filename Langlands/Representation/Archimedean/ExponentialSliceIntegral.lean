import Langlands.Representation.Archimedean.NormalizedConjugationIntegral
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness

/-! # The regular integral formula for a weighted exponential slice -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology
namespace Langlands.Archimedean
open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev sliceIntegralFixed (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => sliceIntegralFixed I a
local notation "Dg(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (Dg(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- The inverse image of the regular locus under the translated exponential. -/
def regularExponentialSlice (a : G) : Set Fixed(a) :=
  {z | IsHarishChandraRegular I (translatedCentralizerExponential I a z)}

omit [I.Boundaryless] [T2Space G] in
theorem IsExponentialSliceQuadraticEigenDistribution.smul
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    {ha : IsCompl Orbit(a) (LinearMap.ker (Dg(a)))}
    {U : Opens Fixed(a)} {T : 𝓓'(U, ℂ)} {ev : ℂ}
    (hT : IsExponentialSliceQuadraticEigenDistribution I hclass a ha T ev) (c : ℂ) :
    IsExponentialSliceQuadraticEigenDistribution I hclass a ha (c • T) ev := by
  refine ⟨fun X => ?_, by rw [map_smul, hT.2, smul_comm]⟩
  rw [ContinuousLinearMap.smul_comp, hT.1 X]
  ext f
  simp

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 4200000 in
/-- A Casimir eigendistribution with a regular class function representative
has a quadratic eigendistribution on the fixed Lie algebra near zero. Its
regular integral formula uses the chosen additive Haar measure exactly. -/
theorem IsHarishChandraCasimirEigenDistribution.exists_regularExponentialSliceIntegral
    (hc : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (Dg(a))))
    [MeasurableSpace Fixed(a)] [BorelSpace Fixed(a)] (ν : Measure Fixed(a)) [ν.IsAddHaarMeasure]
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution I hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn I μ D {g | IsHarishChandraRegular I g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y) :
    ∃ (L : Params(a) ≃L[ℝ] E) (V : Opens Fixed(a)) (T : 𝓓'(V, ℂ)), 0 ∈ V ∧
      IsExponentialSliceQuadraticEigenDistribution I hc a ha T
        (ev + (exponentialSliceDensityPotentialAtZero I hc a ha L : ℂ)) ∧
      HasTestIntegralOn ν T (regularExponentialSlice I a)
        (fun z => fixedExponentialSliceHalfDensity I a L z • θ (translatedCentralizerExponential I a z)) := by
  let d := Module.finrank ℝ Orbit(a)
  let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  obtain ⟨e, L, r, U, hzero, hx, hφ, hr, hU, hρ, hpos, hσ, hσpos, J, S, hJ, hS, heigen⟩ :=
    exists_normalizedExponentialSlice_radialCasimir_eigen I hc a ha hD.1 ev hD.2
  let e₀ := e.toOpenPartialHomeomorph
  let Box := openIntervalBox d (-r) r
  have hBox : (0 : Fin d → ℝ) ∈ Box :=
    mem_openIntervalBox.mpr (fun _ => ⟨neg_lt_zero.mpr hr, hr⟩)
  let : MeasurableSpace Params(a) := borel _
  let : BorelSpace Params(a) := ⟨rfl⟩
  let B : (Fixed(a) × (Fin d → ℝ)) ≃L[ℝ] Params(a) := orbitSliceLinearEquiv k
  let σ := (ν.prod volume).map B
  have : σ.IsAddHaarMeasure := B.isAddHaarMeasure_map _
  obtain ⟨c, hcpos, hC⟩ := IsSmoothHaarRepresentativeOn.exists_normalizedConjugationIntegral
    I μ a e₀ hx e.contMDiffOn_toFun e.contMDiffOn_invFun ⟨0, hzero⟩ L σ
    (contMDiff_fixedExponentialConjugationSlice I a) hφ
    (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hc) hD.1 hρ hpos
    (isOpen_setOf_isHarishChandraRegular I) hθ
  let η := translatedCentralizerExponential I a
  have hval : HasTestIntegralOn ν S (regularExponentialSlice I a) (fun z => c • θ (η z)) := by
    refine hasTestIntegralOn_of_orbitSliceLinearEquiv ⟨0, hBox⟩ k ν hJ hS hC ?_
    intro p _ hp
    let g : G := boundarylessExponential I p.1.val
    constructor
    · change IsHarishChandraRegular I (g * η p.2 * g⁻¹)
      rw [IsHarishChandraRegular, adjointGeneralizedFixedDimension_conjugation]
      exact hp
    · exact congrArg (fun w : ℂ => c • w) (hclass _ _ (isConj_iff.mpr ⟨g, rfl⟩).symm)
  have hSinv := isInvariantUnderLinearFields_normalizedExponentialSliceFactor
    I hc a ha e hx hφ L hD.1 hρ hpos k (by linarith : -r < r) hJ hS
  obtain ⟨V, hVU, hV, hT⟩ := exists_exponentialSliceSquareRootDistribution_quadratic_eigen
    I hc a μ ha L hU hσ hσpos S hSinv ev heigen
  refine ⟨L, V, _, hV, hT.smul I hc a (c : ℂ)⁻¹, ?_⟩
  intro f hf
  let j : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.monoCLM ℝ
  have hj : (j f : Fixed(a) → ℝ) = f := by simp [j, hVU]
  let δ := fixedExponentialSliceHalfDensity I a L
  have hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun z hz => (hσpos z hz).ne'
  let u := localScalarMultiplierCLM hδ (j f)
  have hu : tsupport u ⊆ tsupport f :=
    (tsupport_mul_subset_left : tsupport u ⊆ tsupport (j f)).trans (by rw [hj])
  change (c : ℂ)⁻¹ • S u = _
  rw [hval u (hu.trans hf), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  have hn := Complex.ofReal_ne_zero.mpr hcpos.ne'
  change (c : ℂ)⁻¹ • ((u z : ℂ) * c • θ (η z)) = (f z : ℂ) * δ z • θ (η z)
  rw [show u z = j f z * δ z from rfl, hj, Complex.ofReal_mul, smul_eq_mul,
    Complex.real_smul, Complex.real_smul]
  field_simp

end Langlands.Archimedean
