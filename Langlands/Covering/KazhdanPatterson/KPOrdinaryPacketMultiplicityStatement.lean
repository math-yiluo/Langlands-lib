import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketSupportStatement
import Langlands.Covering.KazhdanPatterson.KPLinearResidualLocal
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

/-- Local commutator triviality for residual representations suffices to
make each ordinary trace and determinant fibre a subsingleton. -/
def KPOrdinaryPacketMultiplicityStatement : Prop :=
  KPRankTwoLocalResidualStatement →
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (FinitePlace K)),
  let W := {v // v ∉ V}
  let π := canonicalAction K 1
  ∀ A : Set (Submodule ℂ (CanonicalL2 K 1)), (∀ P ∈ A, IsIrreducibleSubrepresentation π P) →
  let I := {i : A // OutsideSpherical (K := K) V i.val}
  ∀ (x : I → W → Pair) (y : W → Pair),
    (∀ i, OutsideEigen (K := K) i.val.val (x i) ∧
      ∃ D : IsobaricData K, KPHasIsobaricParameters (V := V) D (fun w => Eigenvalues.ofTuple (x i w))) →
  let s := {j | ∀ w, RankTwoMoments.trace (x j w) = RankTwoMoments.trace (y w) ∧
    det (x j w) = det (y w)}
  let P := fun i : s => i.val.val.val
  Subsingleton (↥s) ∧ ∀ i : s, ∀ B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1,
    (∑' j : s, kpDiscreteTraceWeight A B (P j)) = kpDiscreteTraceWeight A B (P i)

end Langlands.KazhdanPatterson
