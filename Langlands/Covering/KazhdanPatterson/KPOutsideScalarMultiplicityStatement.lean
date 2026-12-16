import Langlands.Covering.KazhdanPatterson.KPLinearLocalCommutation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula
open Langlands.Analysis Langlands.Global.RestrictionSplitCentre _root_.MeasureTheory

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

/-- For the canonical general linear quotient, scalar actions agreeing outside
finitely many places determine the irreducible summand as a subspace. -/
def KPOutsideScalarMultiplicityStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  let G := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
  ∀ (hG : IsConnectedReductive G) (s : Finset (Place K)),
  let R := canonicalL2RightAction K G centralSplitTorusCharacter hG
  ∀ V W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure K G)),
    IsIrreducibleSubrepresentation R V → IsIrreducibleSubrepresentation R W →
    (∀ i : Place K, i ∉ s → ∀ a : PlaceGroupPoints K G i, ∃ c : ℂ,
      (∀ x ∈ V, R (ofPlace K G i a) x = c • x) ∧
      (∀ y ∈ W, R (ofPlace K G i a) y = c • y)) → V = W

end Langlands.KazhdanPatterson
