import Langlands.Representation.RealReductive.NondegenerateLimitFromStrictSeeds
import Langlands.Representation.RealReductive.FullSliceUnitaryCharacter
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityProof
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.BlattnerModelDescentProof

/-! # Strict regular seeds from Blattner models and their Cartan trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G} {t : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (t →ₗ[ℝ] ℂ)} {ν : t →ₗ[ℝ] ℂ}

/-- A full-slice regular seed whose Harish-Chandra module also satisfies
the strict minimal-parabolic coinvariant inequalities. -/
def IsStrictRegularSeed (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    {Δ : Set (t →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (ν : t →ₗ[ℝ] ℂ) (μ : Measure R.zeroGroup) (π : HilbertRepresentation.{v,w} G) : Prop :=
  R.IsFullSliceRegularSeed ht hΔ ν μ π ∧ (hilbertGKModule R π).HasStrictCoinvariants

theorem IsBlattnerModel.exists_strictRegularSeed [ConnectedSpace G]
    {X : GKModule.{u,v,w} R} (hx : R.IsBlattnerModel t ν X)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hp : R.IsHarishChandraParameter t ν) (hr : R.IsRegularParameter t ν)
    (he : R.positiveRootsOfForm t ν = Δ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ π : HilbertRepresentation.{v,w} G, R.IsStrictRegularSeed ht hΔ ν μ π ∧
      X.IsEquivalent (hilbertGKModule R π) := by
  have hchar := R.discreteSeriesRegularCharacter_of_fullSlice.{u,v,w}
    (R.zeroGroup_eq_top_of_isCompactCartan ht) (R.lieSplitComponent_eq_bot_of_isCompactCartan ht)
  obtain ⟨π, hπ, heq⟩ := hx.exists_ofParameter (strictCoinvariantSquareIntegrability R)
    htrace hchar inferInstance ht hp hr (μ := μ) inferInstance
  exact ⟨π, ⟨isFullSliceRegularSeed_of_equivalent_blattnerModel (blattnerBottomWeight R)
    ht hΔ he hπ hx heq, heq.hasStrictCoinvariants hx.2.2.2.1⟩, heq⟩

variable (R)

theorem hasStrictRegularSeeds_of_blattnerModels [ConnectedSpace G]
    (hmodels : ∀ (t : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan t →
      ∀ ν, R.IsHarishChandraParameter t ν → R.IsRegularParameter t ν →
      ∃ X : GKModule.{u,v,w} R, R.IsBlattnerModel t ν X)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R) : R.HasStrictRegularSeeds.{u,v,w} := by
  intro t ν Δ ht hΔ hp hr he
  let := R.locallyCompactSpace_zeroGroup
  obtain ⟨X, hx⟩ := hmodels t ht ν hp hr
  obtain ⟨π, hseed, _⟩ := hx.exists_strictRegularSeed htrace ht hΔ hp hr he Measure.haar
  exact ⟨_, π, hseed⟩

/-- Construction on integral covers and the compact trace formula suffice for
existence at each prescribed nondegenerate singular parameter in split rank at most one. -/
theorem nondegenerateLimitExistenceRankOne_of_blattner
    (hbuild : IntegralBlattnerConstructionStatement.{u,v,w})
    (hcover : CompactCartanIntegralCoverStatement R)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R) :
    NondegenerateLimitExistenceRankOneStatement.{u,v,w} R := by
  apply R.nondegenerateLimitExistenceRankOne_of_strictRegularSeeds
  intro _ hc
  exact R.hasStrictRegularSeeds_of_blattnerModels
    (fun _ ht _ hp hr => exists_blattnerModel_of_cover hbuild hcover (blattnerModelDescent R)
      hc ht hp hr) htrace

end Langlands.RealReductive.RealReductiveGroup
