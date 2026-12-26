import Langlands.Ngo.Local.SpringerReduction

/-! # Reduction of the affine Springer fibre over a finite field -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- The split case of Ngô, Proposition 3.2.1, over the finite ground field.
The representation of the reduction tests all algebras and agrees with
the entire affine Springer functor on reduced algebras. -/
def SpringerGroundReductionStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter k p, GenericRegular p a →
    let F := affineSpringer p b ε a
    IsClosedImmersionOnAffines F.ι ∧
    (∃ N : IndSchemePresentation F.toFunctor, N.Projective ∧ N.FiniteType) ∧
    ∀ N : IndSchemePresentation F.toFunctor, N.FiniteType →
      Nonempty N.Reduction ∧ ∀ U : N.Reduction,
        (N.Projective → IsSeparated U.X.hom) ∧
        ∀ (V : CommAlgCat.{u} k) [_root_.IsReduced V], Function.Bijective (U.points V)

end Langlands.Ngo.Local
