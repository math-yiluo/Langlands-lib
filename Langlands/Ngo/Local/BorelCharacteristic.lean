import Langlands.Ngo.PrincipalBorel
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralCentralizer

/-! # Toral components of a fixed characteristic in a Borel Lie algebra -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- The characteristic of a Borel tangent depends only on its toral component.
Only finitely many such components occur for any fixed characteristic. -/
def BorelCharacteristicStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G)
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum), IsCharacteristicMap p χ →
    (∀ (ξ : lieKernel p.torus.toGrp k) (z : Additive (lieKernel G k)),
      z ∈ principalUnipotentLie p →
      Lie.vectorPoints G k (toralVector p ξ + z) ≫ χ =
        Lie.vectorPoints G k (toralVector p ξ) ≫ χ) ∧
    ∀ X : Additive (lieKernel G k),
      {ξ : lieKernel p.torus.toGrp k |
        Lie.vectorPoints G k (toralVector p ξ) ≫ χ = Lie.vectorPoints G k X ≫ χ}.Finite

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.BorelCharacteristicStatement
