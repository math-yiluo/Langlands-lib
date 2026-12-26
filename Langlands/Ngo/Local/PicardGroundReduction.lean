import Langlands.Ngo.Local.SpringerReduction

/-! # Reduction of the local Picard functor over a finite field -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- Finite type stages and a scheme reduction for the local Picard functor
of a split group at a generically regular semisimple rational disc parameter. -/
def PicardGroundReductionStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter k p, GenericRegular p a →
    let F := c.picard a ⋙ forget CommGrpCat
    (∃ N : IndSchemePresentation F, N.FiniteType) ∧
    ∀ N : IndSchemePresentation F, N.FiniteType →
      Nonempty N.Reduction ∧ ∀ (U : N.Reduction) (V : CommAlgCat.{u} k)
        [_root_.IsReduced V], Function.Bijective (U.points V)

end Langlands.Ngo.Local
