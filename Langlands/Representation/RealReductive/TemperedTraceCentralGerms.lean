import Langlands.Representation.RealReductive.CartanSliceTraceExpansion
import Langlands.Representation.RealReductive.DiscreteSeriesCasimirRepresentative
import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityProof

/-! # A common tempered trace representative for the Casimir and central equations -/

set_option backward.isDefEq.respectTransparency false
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter TopologicalSpace Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.Analysis Langlands.Algebra.HarishChandra Langlands.Algebra LieModule
open Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- The central germs, class invariance, Casimir equation and polynomial
bound concern a single smooth representative on the regular locus. -/
def HasTemperedCentralRepresentative (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (θ : G → ℂ) : Prop :=
  ∃ (ν : Measure G) (_ : ν.IsHaarMeasure) (hc : IsHarishChandraClass (G := G) I)
      (D : Test →ₗ[ℂ] ℂ) (ev : ℂ) (Φ : G → ℂ),
    IsHarishChandraCasimirEigenDistribution I hc D ev ∧
    IsSmoothHaarRepresentativeOn I ν D Reg Φ ∧
    (∀ x y, IsConj x y → Φ x = Φ y) ∧ EqOn Φ θ R.regularSet ∧
    HasRegularEigenfunctionGerms Φ (R.expChartCentralCharacter χ) ∧
    ∃ C d : ℝ, 0 ≤ C ∧ ∀ g, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖Φ g‖ ≤ C * (1 + R.cartanLength g) ^ d

open private eqOn_of_test_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}

set_option maxHeartbeats 2400000 in
/-- A tempered irreducible character on a full slice with specified
infinitesimal character supplies all the regular trace data simultaneously. -/
theorem hasTemperedCentralRepresentative_of_trace (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hirr : π.IsIrreducible) (ht : IsTempered R π μ) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ) :
    R.HasTemperedCentralRepresentative χ (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  have hunit : π.IsUnitary := fun g => ht.1 ⟨g,by rw [h₀]; trivial⟩
  have hs : R.lieSplitComponent = ⊥ := by
    apply eq_bot_iff.mpr
    intro Y hY
    exact R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hR hY (by rw [h₀]; trivial)
  have hc := R.isHarishChandraClass hR
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let σ : IrreducibleUnitaryHilbertRepresentation.{v, w} G R.maximalCompact :=
    { Space := π.Space
      action := π.action
      continuous_action := π.continuous_action
      unitary := hunit
      irreducible := hirr
      admissible := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit }
  let f₀ (f : Test) := R.fullSliceTestOfManifoldTest (χ := 1) h₀ hs f
  have hop (f : Test) : σ.integratedAction I ν f = integratedOperator π μ (f₀ f) := by
    ext y
    rw [σ.integratedAction_apply I ν f y]
    exact e.toHomeomorph.measurableEmbedding.integral_map
      (μ := μ) (fun g : G => f.val g • π.action g y)
  have htrace (f : Test) :
      IsTraceClass (integratedOperator π μ (f₀ f)) ∧
        operatorTrace (integratedOperator π μ (f₀ f)) =
          ∫ g : R.zeroGroup, f.val g * Θ g ∂μ :=
    (hasTraceOn_iff_integratedOperator π μ (f₀ f) _).mp (hΘ.2.2 _ (f₀ f).property)
  have htc (f : Test) : IsTraceClass (σ.integratedAction I ν f) := hop f ▸ (htrace f).1
  let T := σ.characterTraceLinear I ν htc
  have hMan (f : Test) : σ.integratedAction I ν f =
      integratedManifoldTestAction I π.action π.continuous_action ν f := by
    ext x
    rw [σ.integratedAction_apply I ν f x, integratedManifoldTestAction_apply]
  have hcentral := R.hasDistributionCentralCharacter_of_trace π hR hirr hunit σ.admissible
    χ hχ ν T (fun f => ⟨hMan f ▸ htc f, congrArg operatorTrace (hMan f)⟩)
  have hinv := (σ.isHarishChandraInvariantEigendistribution_characterTraceLinear I ν hc htc).1
  obtain ⟨ev, hev⟩ := σ.exists_characterTraceLinear_leftCasimir_eigenvalue I ν hc htc
  obtain ⟨Φ,hΦ,hg⟩ := hinv.exists_regularEigenfunctionGerms ν hc
    (R.isMulRightInvariant_of_isHaarMeasure ν) hcentral
  have hclass (x y : G) (he : IsConj x y) : Φ x = Φ y := by
    obtain ⟨g, hg⟩ := isConj_iff.mp he
    rw [show y = g * x * g⁻¹ from hg.symm]
    have heq : g * x * g⁻¹ ∈ Reg ↔ x ∈ Reg := by
      change IsHarishChandraRegular I (g * x * g⁻¹) ↔ _
      rw [IsHarishChandraRegular, adjointGeneralizedFixedDimension_conjugation]
      rfl
    by_cases hx : x ∈ Reg
    · exact (hΦ.conjugation_eq_on_regular ν hc hinv x g hx (heq.mpr hx)).symm
    exact (hΦ.2.1 hx).trans (hΦ.2.1 (mt heq.mp hx)).symm
  have he : EqOn Φ (Θ ∘ e.symm) R.regularSet := by
    have hsub : R.regularSet ⊆ Reg := fun _ hx => R.isHarishChandraRegular_of_isRegular hR hx
    refine eqOn_of_test_integrals_eq (E := R.lieAlgebra) ν R.isOpen_regularSet
      (hΦ.1.continuousOn.mono hsub)
      (hΘ.1.comp e.symm.continuous.continuousOn fun g hg => hg) ?_
    intro f hf
    obtain ⟨hi, heq⟩ := hΦ.2.2 f (hf.trans hsub)
    have hcomp :
        (fun g : R.zeroGroup => f.val (e g) * Θ (e.symm (e g))) =
          fun g : R.zeroGroup => f.val g * Θ g :=
      funext fun g => by
        rw [e.symm_apply_apply]
        rfl
    refine ⟨hi, e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr ?_, ?_⟩
    · change Integrable (fun g : R.zeroGroup => f.val (e g) * Θ (e.symm (e g))) μ
      rw [hcomp]
      exact hΘ.2.1 _ (f₀ f).property
    · calc
        _ = σ.characterTraceLinear I ν htc f := heq.symm
        _ = ∫ g : R.zeroGroup, f.val g * Θ g ∂μ := by
          rw [σ.characterTraceLinear_apply I ν htc f, hop]
          exact (htrace f).2
        _ = _ :=
          ((e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
            (fun g : G => f.val g * (Θ ∘ e.symm) g)).trans
            (congrArg (fun h => ∫ g, h g ∂μ) hcomp)).symm
  obtain ⟨C,d,hC,_,hb⟩ := temperedCharacterBasicInequality R hR h₀ μ inferInstance π Θ hirr ht hΘ
  refine ⟨ν, inferInstance, hc, T, ev, Φ, ⟨hinv,hev⟩, hΦ, hclass, he, hg, C, d, hC, ?_⟩
  intro g hreg
  rw [he hreg]
  exact hb (e.symm g) hreg

end Langlands.RealReductive.RealReductiveGroup
