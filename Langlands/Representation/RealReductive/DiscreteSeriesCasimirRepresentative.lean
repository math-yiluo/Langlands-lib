import Langlands.Representation.RealReductive.FullSliceSmoothCharacter
import Langlands.Representation.RealReductive.CartanCompactRegularTrace
import Langlands.Representation.RealReductive.DiscreteSeriesRayGrowth
import Langlands.Representation.Archimedean.ExponentialSliceIntegral

/-! # Casimir representatives of discrete series characters on a full slice -/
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

/-- The given function agrees on the regular set with a smooth class representative
of a conjugation-invariant Casimir eigendistribution for a Haar measure. -/
def HasRegularCasimirRepresentative (θ : G → ℂ) : Prop :=
  ∃ (ν : Measure G) (_ : ν.IsHaarMeasure) (hc : IsHarishChandraClass (G := G) I)
      (D : Test →ₗ[ℂ] ℂ) (ev : ℂ) (Φ : G → ℂ),
    IsHarishChandraCasimirEigenDistribution I hc D ev ∧
    IsSmoothHaarRepresentativeOn I ν D Reg Φ ∧
    (∀ x y, IsConj x y → Φ x = Φ y) ∧ EqOn Φ θ R.regularSet

open private eqOn_of_test_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction

variable [ConnectedSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A trace formula on the full slice identifies the supplied character with
the regular values of the Casimir eigenfunction representative. -/
theorem hasRegularCasimirRepresentative_of_unitary (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    R.HasRegularCasimirRepresentative (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  have hR := R.isInnerType_of_connectedSpace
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
  let f₀ (f : Test) := R.fullSliceTestOfManifoldTest (χ := χ) h₀ hs f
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
  obtain ⟨Φ, hΦ, -⟩ := σ.exists_regularTraceRepresentative I ν hc htc
  obtain ⟨ev, hev⟩ := σ.exists_characterTraceLinear_leftCasimir_eigenvalue I ν hc htc
  have hinv := (σ.isHarishChandraInvariantEigendistribution_characterTraceLinear I ν hc htc).1
  refine ⟨ν, inferInstance, hc, σ.characterTraceLinear I ν htc, ev, Φ, ⟨hinv, hev⟩, hΦ, ?_, ?_⟩
  · intro x y he
    obtain ⟨g, hg⟩ := isConj_iff.mp he
    have hy : y = g * x * g⁻¹ := hg.symm
    rw [hy]
    have heq : g * x * g⁻¹ ∈ Reg ↔ x ∈ Reg := by
      rw [← R.regularSet_eq_harishChandraRegular]
      change R.weylDiscriminant _ ≠ 0 ↔ R.weylDiscriminant _ ≠ 0
      rw [R.weylDiscriminant_conjugate]
    by_cases hx : x ∈ Reg
    · exact (hΦ.conjugation_eq_on_regular ν hc hinv x g hx (heq.mpr hx)).symm
    exact (hΦ.2.1 hx).trans (hΦ.2.1 (mt heq.mp hx)).symm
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

/-- Unitarity on the zero group suffices for the discrete series when the
zero group is the whole group. -/
theorem hasRegularCasimirRepresentative_of_discreteSeries (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (hirr : π.IsIrreducible) (hπ : IsDiscreteSeries R π μ)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    R.HasRegularCasimirRepresentative (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  have hunit : π.IsUnitary := fun g => hπ.1 ⟨g, by rw [h₀]; trivial⟩
  exact R.hasRegularCasimirRepresentative_of_unitary h₀ hs hirr hunit hΘ

end Langlands.RealReductive.RealReductiveGroup
