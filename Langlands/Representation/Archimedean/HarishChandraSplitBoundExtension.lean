import Langlands.Representation.Archimedean.HarishChandraFixedSliceTests
import Langlands.Representation.Archimedean.HarishChandraIntegratedTraceClass

/-! # Character regularity from discriminant bounds at split points -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold
open Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Split(" a ")" => IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))
private abbrev extensionFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => extensionFixedModule I a

set_option maxHeartbeats 4200000 in
/-- A local regular discriminant bound at a split point extends a smooth
representative of an invariant Casimir eigendistribution across that point. -/
theorem IsHarishChandraCasimirEigenDistribution.exists_localHaar_of_bound
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (ha : Split(a)) {D : Test →ₗ[ℂ] ℂ} {eigenvalue : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution I hclass D eigenvalue)
    {Θ : G → ℂ} (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ)
    (hb : HasLocalRegularDiscriminantBound I Θ a) :
    ∃ U : Opens G, a ∈ U ∧ ∃ η : G → ℂ, IsLocalHaarRepresentativeOn I μ D U η := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let d := Module.finrank ℝ Orbit(a)
  let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  obtain ⟨e, L, r, U, hzero, hx, hφ, hr, hU, hρ, hpos, hσ, hσpos, J, S, hJ, hS, heigen⟩ :=
    exists_normalizedExponentialSlice_radialCasimir_eigen I hclass a ha hD.1 eigenvalue hD.2
  have hSinv := isInvariantUnderLinearFields_normalizedExponentialSliceFactor
    I hclass a ha e hx hφ L hD.1 hρ hpos k (by linarith : -r < r) hJ hS
  obtain ⟨V, hVU, hV, hT⟩ :=
    exists_exponentialSliceSquareRootDistribution_quadratic_eigen
      I hclass a μ ha L hU hσ hσpos S hSinv eigenvalue heigen
  let ν : Measure Fixed(a) := Measure.addHaar
  obtain ⟨c, s, hs, hreg⟩ := exists_regularSliceTestDensityNear_of_smoothHaarRepresentative I
    hclass μ a e hzero hx hφ L hD.1 hρ hpos k hr hJ hS ha hVU hσ hσpos ν hΘ
  have hm := measurable_fixedSliceRegularDensity I a L c (measurable_regular_haar I μ hΘ)
  have hz (y : Fixed(a)) (hy : y ∉ realAdjointRegularSet (realAdjointFixedSubalgebra I a)) :
      fixedSliceRegularDensity I a L c Θ y = 0 := Set.indicator_of_notMem hy _
  have hW := IsExponentialSliceQuadraticEigenDistribution.fixedSliceDensityNear I hclass hT ν
    hm hz (hb.fixedSlice I hclass μ a ha L c) hV hs hreg
  obtain ⟨W, hWU, hW₀, v, hv⟩ :=
    HasLocallyIntegrableRealTestDensityNear.of_exponentialSliceSquareRootDistribution
      I a L hVU hσ hσpos hW
  exact exists_localHaarRepresentative_of_exponentialSliceFactorDensity I hclass μ a e hzero hx hφ L
    hD.1 hρ hpos k hr hWU hW₀ hJ hS ν hv

namespace IrreducibleUnitaryHilbertRepresentation

/-- All smooth representatives of the trace on the regular locus satisfy
the local discriminant bound at each point with split fixed space. -/
def HasSplitRegularTraceBounds (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G}
    (π : IrreducibleUnitaryHilbertRepresentation G K) : Prop :=
  ∀ (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) (Θ : G → ℂ),
    IsSmoothHaarRepresentativeOn I μ (π.characterTraceLinear I μ hTrace) Reg Θ →
      ∀ a : G, Split(a) → HasLocalRegularDiscriminantBound I Θ a

/-- It suffices to establish the regular discriminant bounds at split points.
Compactness of the subgroup suffices for the trace-class step. -/
theorem exists_regularCharacterFunction_of_splitRegularTraceBounds
    (hclass : IsHarishChandraClass (G := G) I) {K : Subgroup G} (hK : IsCompact (K : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] (π : IrreducibleUnitaryHilbertRepresentation G K)
    (hb : π.HasSplitRegularTraceBounds I μ) :
    ∃ θ : G → ℂ, π.IsRegularCharacterFunction I μ θ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Finite (ConnectedComponents G) := hclass.2.1
  have hTrace := π.isTraceClass_integratedAction_of_finiteComponents I μ
  obtain ⟨Θ, hΘ, _⟩ := π.exists_regularTraceRepresentative I μ hclass hTrace
  obtain ⟨eigenvalue, heigen⟩ := π.exists_characterTraceLinear_leftCasimir_eigenvalue I μ hclass hTrace
  have hD : IsHarishChandraCasimirEigenDistribution I hclass (π.characterTraceLinear I μ hTrace) eigenvalue :=
    ⟨(π.isHarishChandraInvariantEigendistribution_characterTraceLinear I μ hclass hTrace).1, heigen⟩
  exact π.exists_regularCharacterFunction_of_splitLocalHaar I μ hclass hTrace fun a ha =>
    hD.exists_localHaar_of_bound I hclass μ a ha hΘ (hb hTrace Θ hΘ a ha)

end IrreducibleUnitaryHilbertRepresentation

end Langlands.Archimedean
