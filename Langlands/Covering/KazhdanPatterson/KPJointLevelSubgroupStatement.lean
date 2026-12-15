import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.CentralCoverAutomorphicForms

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson

open Langlands.Global NumberField IsDedekindDomain KTheory KPTraceCoverData
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.CentralCover
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The joint level maps onto a finite level of the adelic cover. -/
def KPJointLevelSubgroupStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0)
    (V : Finset (Global.FinitePlace K))
    (_hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n),
  letI := C.topology
  letI := C.datum.adelicTopology
  let U := kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
  let ι := fun v : V => C.traceFiniteInclusion v.val
  let σ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
  ∀ B : ∀ v, LocalSplitData (projection (σ v)),
  letI : ∀ v, TopologicalSpace (σ v).Extension := fun v => (B v).topology
  haveI : ∀ v, IsTopologicalGroup (σ v).Extension := fun v => (B v).isTopologicalGroup
  ∀ L : ∀ v, OpenSubgroup (σ v).Extension,
    IsFiniteLevelSubgroup (kpCoverProjection C.datum)
      ((kpJointLevel ι U (fun v => (L v).toSubgroup)).map C.traceFiniteMap)

end Langlands.KazhdanPatterson
