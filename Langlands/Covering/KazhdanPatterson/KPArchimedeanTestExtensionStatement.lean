import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverStatement
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.CentralCoverLocalFinitenessStatement

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology MeasureTheory Langlands.Global Langlands.Covering.CentralCover
open scoped ContDiff Manifold
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

/-- A Lie atlas on the full archimedean subgroup permitting realization
of smooth test integrals as cover convolutions at any fixed finite level. -/
def KPArchimedeanTestExtensionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    letI := D.adelicTopology
    let Γ := kpPureArchimedeanSubgroup D
    let E := D.cocycle.Extension
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (_ : ChartedSpace V Γ), LieGroup 𝓘(ℝ, V) ∞ Γ ∧
      ∀ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Γ] [BorelSpace Γ]
        (μ : Measure E) [μ.IsHaarMeasure] (m : Measure Γ) [m.IsHaarMeasure]
        (U : Subgroup E), IsFiniteLevelSubgroup (kpCoverProjection D) U →
        ∀ f : Γ → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f → HasCompactSupport f →
          ∃ k : E → ℂ, IsCoverTestFunction (kpCoverProjection D) k ∧
            ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
              (u : E → W), (∀ (x : E) (l : U), u (x * l.val) = u x) →
              (∫ x, k x • u x ∂μ) = ∫ a, f a • u a.val ∂m

end Langlands.KazhdanPatterson
