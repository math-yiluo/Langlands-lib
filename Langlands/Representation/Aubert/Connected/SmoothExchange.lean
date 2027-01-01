import Langlands.Representation.Aubert.Connected.FiniteAdjunction
import Langlands.CategoryTheory.DualityExchangeNormalization

/-! # The Jacquet comparison for the smooth dual -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected

open GroupScheme
open Langlands.CategoryTheory.DualityExchange

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

/-- For the specified second adjunctions and the integral induction comparisons,
the two mates with target the dual of opposite Jacquet restriction both equal
the finite-length Jacquet duality map. -/
def RationalSmoothExchangeStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) (K : Finset (aubertRoots hG i ν)),
    haveI := hG.isAffineHom
    haveI : (rationalFiniteLengthContragredient.{u,max (u+1) v} hG).IsEquivalence :=
      inferInstanceAs ((Finite.dual.{u,v} hG).inverse.IsEquivalence)
    haveI : (rationalFiniteLengthContragredient.{u,max (u+1) v}
        (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)).IsEquivalence :=
      inferInstanceAs ((Finite.dual.{u,v} (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)).inverse.IsEquivalence)
    let a := Finite.second.{u,v} hG i ν hi hν K
    let a' := Finite.oppositeSecond.{u,v} hG i ν hi hν K
    let b := Finite.frobenius.{u,v} hG i ν hi hν K
    let b' := Finite.oppositeFrobenius.{u,v} hG i ν hi hν K
    let p := (Finite.inductionDual.{u,v} hG i ν hi hν K).symm
    let q := (Finite.oppositeInductionDual.{u,v} hG i ν hi hν K).symm
    let z := Finite.jacquetDual.{u,v} hG i ν hi hν K
    secondToFirst b a p = z ∧ firstToSecond a' b' q = z ∧
      Exchanges a b a b p (firstToSecond a b p) z ∧
      Exchanges a' b' a' b' q z (secondToFirst b' a' q)

end Langlands.Aubert.General.RationalPointFamily.Connected
