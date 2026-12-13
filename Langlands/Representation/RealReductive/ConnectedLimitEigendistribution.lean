import Langlands.Representation.RealReductive.ConnectedLimitTrace
import Langlands.Representation.RealReductive.GlobalCharacterDistribution
import Langlands.Representation.RealReductive.HarishChandraTraceCentralCharacter
import Langlands.Representation.RealReductive.RegularCartanCharacterRoundTrip
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.Archimedean.HarishChandraRegularGermEquations

/-! # The trace of an irreducible connected limit is an invariant eigendistribution -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  Langlands.Algebra Langlands.Geometry.Manifold
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IsLimitOfDiscreteSeries

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G))

variable (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- The trace of the limit on manifold tests, using the given Haar measure on the full slice. -/
def manifoldTrace : Test →ₗ[ℂ] ℂ :=
  (hlim.traceLinear (χ := 1) μ).comp (R.fullSliceTestEquiv
    (R.zeroGroup_eq_top_of_isCompactCartan hlim.1)
    (R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1)).toLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- The manifold trace agrees with the global character for the transported measure. -/
theorem manifoldTrace_eq_global [MeasurableSpace G] [BorelSpace G] (h₀ : R.zeroGroup = ⊤)
    (h : HasGlobalCharacter R δ (μ.map (R.fullSliceEquiv h₀))) :
    hlim.manifoldTrace μ = h.manifoldTrace := by
  let e := R.fullSliceEquiv h₀
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1
  ext f
  rw [h.manifoldTrace_eq]
  change operatorTrace (integratedOperator δ μ (R.fullSliceTestEquiv h₀ hs f : TestFunction R 1)) = _
  apply congrArg operatorTrace
  ext1 x
  change (∫ g : R.zeroGroup, f.val g • δ.action g x ∂μ) = ∫ g : G, f.val g • δ.action g x ∂μ.map e
  exact (e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
    (fun g : G => f.val g • δ.action g x)).symm

/-- Continuity and conjugation invariance of the trace of a limit. -/
theorem invariant_manifoldTrace : IsConjugationInvariantDistribution I (hlim.manifoldTrace μ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  let e := R.fullSliceEquiv h₀
  let : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  obtain ⟨C, hC⟩ := hlim.exists_multiplicityBound
  have h := (globalCharacter A G R R.isInnerType_of_connectedSpace δ C
    (R.isAdmissibleLC_of_isLimitOfDiscreteSeries hlim) hC (μ.map e) μ).1
  rw [hlim.manifoldTrace_eq_global μ h₀ h]
  exact h.invariant_manifoldTrace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The scalar action on the Harish-Chandra module yields the differential
equations for the trace without requiring a unitary Hilbert realization. -/
theorem central_manifoldTrace (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R δ.toFrechet) ξ) :
    HasDistributionCentralCharacter (hlim.manifoldTrace μ) (R.expChartCentralCharacter ξ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hadm := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hlim
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1
  let t := R.fullSliceTestEquiv (χ := 1) h₀ hs
  let e := LieEnvelopingEquiv.center R.expChartEnvelopingEquiv
  intro z f
  let z₀ := e.symm z
  have hz : R.chartEnvelopingHom z₀.val = z.val :=
    (R.chartEnvelopingHom_eq_expChartEnvelopingEquiv _).trans
      (congrArg Subtype.val (e.apply_symm_apply z))
  have ht : t (leftRegularTestEnvelopingAction I z.val f) =
      R.fullSliceEnvelopingTest h₀ hs z₀.val (t f) := by
    rw [← hz]
    rfl
  change operatorTrace (integratedOperator δ μ (t (leftRegularTestEnvelopingAction I z.val f))) =
    ξ z₀ * operatorTrace (integratedOperator δ μ (t f))
  rw [ht, integratedOperator_fullSliceEnvelopingTest_eq_smul δ μ R.isInnerType_of_connectedSpace
    h₀ hs hadm ξ hξ z₀ (t f), operatorTrace_smul _ _ (hlim.traceClass μ (t f))]

/-- The trace of an irreducible connected limit is an invariant eigendistribution. -/
theorem eigendistribution [T2Space G] [SecondCountableTopology G] (hirr : δ.IsIrreducible) :
    IsHarishChandraInvariantEigendistribution I (hlim.manifoldTrace μ) := by
  have hadm := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hlim
  have hi := ((irreducibleAdmissibleCharacters A G R δ.toFrechet hirr hadm).2 _ _
    (isHarishChandraModuleOf_harishChandra R δ.toFrechet)).1 R.isInnerType_of_connectedSpace
  obtain ⟨ξ, hξ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hi
  refine ⟨hlim.invariant_manifoldTrace μ, fun z hz => ?_⟩
  let z₀ : Z := ⟨z, Subalgebra.mem_center_iff.mpr fun a => (hz a).symm⟩
  exact ⟨_, hlim.central_manifoldTrace μ ξ hξ z₀⟩

end Langlands.RealReductive.RealReductiveGroup.IsLimitOfDiscreteSeries
