import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverStatement
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.CentralCoverAutomorphicForms

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology Langlands.Global Langlands.Covering.CentralCover
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

/-- The full infinite preimage times a sufficiently small finite level
embeds as an open subgroup of the covering group. -/
def KPArchimedeanOpenProductStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    letI := D.adelicTopology
    ∀ U : Subgroup D.cocycle.Extension, IsFiniteLevelSubgroup (kpCoverProjection D) U →
      ∃ L : Subgroup D.cocycle.Extension, L ≤ U ∧ IsCompact (L : Set D.cocycle.Extension) ∧
        IsFiniteLevelSubgroup (kpCoverProjection D) L ∧
        ∃ j : (kpPureArchimedeanSubgroup D) × L →* D.cocycle.Extension,
          IsOpenEmbedding j ∧ ∀ x, j x = x.1.val * x.2.val

end Langlands.KazhdanPatterson
