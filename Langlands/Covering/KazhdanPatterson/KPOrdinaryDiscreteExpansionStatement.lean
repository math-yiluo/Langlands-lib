import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction
import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentStatement
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments

/-- The full ordinary discrete spectrum on outside words, with summands
retained individually, including residual spectrum. -/
def KPOrdinaryDiscreteExpansionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (FinitePlace K)),
  let W := {v // v ∉ V}
  let π := canonicalAction K 1
  ∀ A : Set (Submodule ℂ (CanonicalL2 K 1)), (∀ P ∈ A, IsIrreducibleSubrepresentation π P) →
    A.Pairwise (fun P Q => P ⟂ Q) → (sSup A).topologicalClosure = discretePart π →
  let I := {i : A // OutsideSpherical (K := K) V i.val}
  ∃ z : I → W → Pair,
    (∀ i, OutsideEigen (K := K) i.val.val (z i) ∧
      ∃ D : IsobaricData K, KPHasIsobaricParameters (V := V) D (fun w => Eigenvalues.ofTuple (z i w))) ∧
    ∀ B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1,
      OutsideFixed (K := K) V B → IsTraceClass (ordinaryDiscrete (K := K) B) →
      KPDiscreteWordSum z (fun i => kpDiscreteTraceWeight A B i.val.val)
        (fun l => operatorTrace (ordinaryDiscrete (K := K) (ordinaryWordOperator (K := K) V l * B)))

end Langlands.KazhdanPatterson
