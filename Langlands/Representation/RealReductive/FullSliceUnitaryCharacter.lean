import Langlands.Representation.RealReductive.CartanCompactRegularTrace
import Langlands.Representation.Archimedean.HarishChandraSplitBoundExtension
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.FullSliceEnvelopingIntegration

/-! # Regular characters of irreducible unitary representations on the full slice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Langlands.Archimedean Langlands.Geometry.Manifold Langlands.Analysis
  Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- Regard an irreducible unitary representation as an admissible representation
for the manifold formulation of the regular character theorem. -/
def unitaryManifoldRepresentation (π : HilbertRepresentation.{v,w} G)
    (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    IrreducibleUnitaryHilbertRepresentation.{v,w} G R.maximalCompact where
  Space := π.Space
  action := π.action
  continuous_action := π.continuous_action
  unitary := hu
  irreducible := hi
  admissible := R.isAdmissible_of_isIrreducible_isUnitary π hi hu

variable [ConnectedSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- A regular character for the full slice, with covariance under scalar
central actions. The split character is arbitrary since the split Lie component vanishes. -/
theorem exists_regularCharacter_fullSlice_of_unitary (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (π : HilbertRepresentation.{v,w} G)
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (χ : R.splitComponent →* ℂˣ) :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) π χ μ Θ ∧
      ∀ (z : Subgroup.center G) (hz : (z : G) ∈ R.zeroGroup) (c : ℂ),
        (∀ x : π.Space, π.action (z : G) x = c • x) →
        ∀ g : R.zeroGroup, Θ (⟨(z : G), hz⟩ * g) = c * Θ g := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e := R.fullSliceEquiv h₀
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let σ := R.unitaryManifoldRepresentation π hi hu
  have hI := R.isInnerType_of_connectedSpace
  have hc := R.isHarishChandraClass hI
  have hb : σ.HasSplitRegularTraceBounds I ν := by
    intro hTrace θ hθ a _
    have hD := σ.isHarishChandraInvariantEigendistribution_characterTraceLinear I ν hc hTrace
    obtain ⟨M, _, hm⟩ := R.hasLocallyBoundedWeylNumerator_of_eigendistribution h₀ ν hD hθ a
    exact ⟨M, hm⟩
  obtain ⟨θ, hθ, hz, htr⟩ := σ.exists_regularCharacterFunction_of_splitRegularTraceBounds I hc
    R.isCompact_maximalCompact ν hb
  have ht (f : TestFunction R χ) : Integrable (fun g : R.zeroGroup => f.val g * θ g) μ ∧
      HasTraceOn π.action R.zeroGroup μ f.val (∫ g : R.zeroGroup, f.val g * θ g ∂μ) := by
    let q := (R.fullSliceTestEquiv (χ := χ) h₀ hs).symm f
    obtain ⟨hint, htc, hvalue⟩ := htr q
    let emb := e.toHomeomorph.measurableEmbedding
    refine ⟨emb.integrable_map_iff.mp hint, (hasTraceOn_iff_integratedOperator π μ f _).mpr ?_⟩
    have he : integratedOperator π μ f = σ.integratedAction I ν q := by
      apply ContinuousLinearMap.ext
      intro x
      rw [show integratedOperator π μ f x = _ from R.integratedOperator_fullSliceTestEquiv (χ := χ) h₀ hs μ π q x,
        integratedManifoldTestAction_apply]
      exact (σ.integratedAction_apply I ν q x).symm
    rw [he]
    exact ⟨htc, hvalue.trans (emb.integral_map (fun g : G => f.val g * θ g))⟩
  refine ⟨θ ∘ Subtype.val, ⟨?_, fun f hf => (ht ⟨f, hf⟩).1, fun f hf => (ht ⟨f, hf⟩).2⟩,
    fun z _ c h g => hz z c h g⟩
  exact hθ.comp continuous_subtype_val.continuousOn (fun _ hx => R.isHarishChandraRegular_of_isRegular hI hx)

/-- On a connected full slice the discrete-series regular character statement
follows by applying the unitary result with the prescribed central character. -/
theorem discreteSeriesRegularCharacter_of_fullSlice (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) : DiscreteSeriesRegularCharacterStatement.{u,v,w} R := by
  intro _ μ hμ π χ ζ hi hd _ hω
  have hu : π.IsUnitary := fun g => hd.1 ⟨g, h₀.ge trivial⟩
  obtain ⟨Θ, hΘ, hz⟩ := R.exists_regularCharacter_fullSlice_of_unitary h₀ hs π hi hu μ χ
  exact ⟨Θ, hΘ, fun z h g => hz z h (ζ z) (hω z) g⟩

end Langlands.RealReductive.RealReductiveGroup
