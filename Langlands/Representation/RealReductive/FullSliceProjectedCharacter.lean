import Langlands.Analysis.CompactAverageLocallyIntegrablePairing
import Langlands.Representation.Archimedean.CentralTestAverage
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.FullSliceProjectedTrace
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

/-! # Central projection of full-slice character distributions -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
open TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "K" => R.maximalCompact
local notation "HC(" π ")" => harishChandraSpace R (HilbertRepresentation.toFrechet π)
local notation "dU(" π ")" =>
  UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (HilbertRepresentation.toFrechet π))

variable (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}

local notation "e" => R.fullSliceEquiv h₀
local notation "m" => μ.map e

/-- Pair the transported slice character with a group test using the pushed-forward Haar measure. -/
def fullSliceCharacterPairing (Θ : R.zeroGroup → ℂ) (f : ManifoldTestFunction I G) : ℂ :=
  ∫ g : G, f.val g * Θ ((e).symm g) ∂m

include h₀ hs in
private theorem operatorTrace_fullSliceTestEquiv (π : HilbertRepresentation.{v, w} G)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (f : ManifoldTestFunction I G) :
    operatorTrace (integratedOperator π μ (R.fullSliceTestEquiv h₀ hs f : TestFunction R χ)) =
      R.fullSliceCharacterPairing h₀ μ Θ f := by
  let t : TestFunction R χ := R.fullSliceTestEquiv h₀ hs f
  have h := (hasTraceOn_iff_integratedOperator π μ t _).mp (hΘ.2.2 t.val t.property)
  have hmap := (e).toHomeomorph.measurableEmbedding.integral_map (μ := μ)
    (fun g => f.val g * Θ ((e).symm g))
  change R.fullSliceCharacterPairing h₀ μ Θ f =
    ∫ g : R.zeroGroup, f.val ((e) g) * Θ ((e).symm ((e) g)) ∂μ at hmap
  rw [h.2]
  change (∫ g : R.zeroGroup, f.val (g : G) * Θ g ∂μ) = _
  simp only [ContinuousMulEquiv.symm_apply_apply] at hmap
  simpa only [fullSliceEquiv_apply] using hmap.symm

include h₀ hs in
/-- On a full slice, moving a central projector to the test gives the trace
pairing on its embedded Harish-Chandra module. -/
theorem fullSliceCharacter_pairing_eq_of_projector (hR : R.IsInnerType)
    (π τ : HilbertRepresentation.{v, w} G)
    (hπ : IsAdmissibleLC π.action K) (hτ : IsAdmissibleLC τ.action K)
    {Θ Ψ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (hΨ : IsRegularCharacterFunction τ χ μ Ψ)
    (A : HC(π) →ₗ[ℂ] HC(τ)) (hA : Function.Injective A)
    (hAK : ∀ k x, A (harishChandraKAction R π.toFrechet k x) =
      harishChandraKAction R τ.toFrechet k (A x))
    (hAL : ∀ X x, A (harishChandraLieAction R π.toFrechet X x) =
      harishChandraLieAction R τ.toFrechet X (A x))
    (z : R.envelopingCenter) (hz : IsIdempotentElem (dU(τ) z.val))
    (hAz : A.range = (dU(τ) z.val).range) (f : ManifoldTestFunction I G) :
    R.fullSliceCharacterPairing h₀ μ Ψ
      (leftRegularTestEnvelopingAction I (R.expChartEnvelopingEquiv z.val) f) =
        R.fullSliceCharacterPairing h₀ μ Θ f := by
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : (m).IsHaarMeasure := (e).isHaarMeasure_map μ
  let ν := Measure.haarMeasure (⊤ : PositiveCompacts K)
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  let z' := R.expChartEnvelopingEquiv z.val
  let q := leftRegularTestEnvelopingAction I z' f
  have hComm (u : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) : Commute z.val u :=
    ((Subalgebra.mem_center_iff.mp z.property) u).symm
  have hComm' (u : UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)) : Commute z' u := by
    obtain ⟨v, rfl⟩ := R.expChartEnvelopingEquiv.surjective u
    exact (hComm v).map R.expChartEnvelopingEquiv
  have hzK (k : K) (x : HC(τ)) :
      dU(τ) z.val (harishChandraKAction R τ.toFrechet k x) =
        harishChandraKAction R τ.toFrechet k (dU(τ) z.val x) := by
    have h := rep_lift_eq R (isGKModule_harishChandra R τ.toFrechet) k z.val x
    rw [innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.property] at h
    exact h.symm
  have hzL (X : R.complexLieAlgebra) (x : HC(τ)) :
      dU(τ) z.val (harishChandraLieAction R τ.toFrechet X x) =
        harishChandraLieAction R τ.toFrechet X (dU(τ) z.val x) := by
    have h := ((hComm (UniversalEnvelopingAlgebra.ι ℂ X)).map (dU(τ))).eq
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h
    exact LinearMap.congr_fun h x
  refine CompactAverage.integral_eq_of_integral_weightedAverage_eq_of_isLeftFinite
    m ν (exists_isLeftFinite_ne_maximalCompact R) q.contMDiff.continuous q.hasCompactSupport
    (R.locallyIntegrable_fullSliceCharacter h₀ hs hΨ) f.contMDiff.continuous f.hasCompactSupport
    (R.locallyIntegrable_fullSliceCharacter h₀ hs hΘ) ?_
  intro a ha
  have havg : leftAverageManifoldTest I ν q a =
      leftRegularTestEnvelopingAction I z' (leftAverageManifoldTest I ν f a) :=
    (leftRegularTestEnvelopingAction_leftAverage_of_central ν (R.hasInnerComplexAdjoint hR)
      ⟨z', Subalgebra.mem_center_iff.mpr fun u => (hComm' u).symm⟩ f a).symm
  change R.fullSliceCharacterPairing h₀ μ Ψ (leftAverageManifoldTest I ν q a) =
    R.fullSliceCharacterPairing h₀ μ Θ (leftAverageManifoldTest I ν f a)
  rw [havg, ← R.operatorTrace_fullSliceTestEquiv h₀ hs μ τ hΨ,
    ← R.operatorTrace_fullSliceTestEquiv h₀ hs μ π hΘ]
  exact R.operatorTrace_fullSlice_average_of_projector h₀ hs μ ν π τ hπ hτ
    A hA hAK hAL z.val hz hAz hzK hzL f ha

end Langlands.RealReductive.RealReductiveGroup
