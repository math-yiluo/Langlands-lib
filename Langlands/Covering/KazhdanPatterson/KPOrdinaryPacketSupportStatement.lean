import Langlands.Covering.KazhdanPatterson.KPOrdinaryDiscreteExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinarySupport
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
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

/-- A matching ordinary fibre has a single cuspidal summand with its full
compression weight, or consists entirely of noncuspidal summands with the
same two rank-one blocks. -/
def KPOrdinaryPacketSupportStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (FinitePlace K)),
  let W := {v // v ∉ V}
  let π := canonicalAction K 1
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
  let cusp := canonicalFullAEL2CuspidalSubmodule K G centralSplitTorusCharacter
    parabolicDynamic (isConnectedReductive_generalLinear K (Fin (1 + 1)))
  ∀ A : Set (Submodule ℂ (CanonicalL2 K 1)), (∀ P ∈ A, IsIrreducibleSubrepresentation π P) →
  let I := {i : A // OutsideSpherical (K := K) V i.val}
  ∀ (x : I → W → Pair) (y : W → Pair), (∀ i, OutsideEigen (K := K) i.val.val (x i)) →
  let s := {j | ∀ w, RankTwoMoments.trace (x j w) = RankTwoMoments.trace (y w) ∧
    det (x j w) = det (y w)}
  let P := fun i : s => i.val.val.val
  ∀ D : IsobaricData K, (∃ j : s, KPHasIsobaricParameters (V := V) D
    (fun w => Eigenvalues.ofTuple (x j.val w))) →
  (∃ S : CuspidalOperatorRealization K 1,
    D = IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
    (∀ i, P i = cuspidalRealizationClosure K 1 S) ∧
    ∀ B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1,
      (∑' i : s, kpDiscreteTraceWeight A B (P i)) =
        kpDiscreteTraceWeight A B (cuspidalRealizationClosure K 1 S)) ∨
  ((∀ i, ¬ P i ≤ cusp) ∧
    ∃ c : Fin 2 → PositiveRankCuspidalClass K, D = Finset.univ.val.map c ∧ ∀ j, (c j).rank = 1)

end Langlands.KazhdanPatterson
