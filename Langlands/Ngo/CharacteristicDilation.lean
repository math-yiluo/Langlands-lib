import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.Lie.VectorAction

/-! # Dilation of the Lie characteristic map -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo

/-- Scalar multiplication on the Lie algebra induces the toral dilation on
its quotient, on arbitrary tests over the ground field. -/
def CharacteristicDilationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ d : SchemeAction (Gm (Spec (CommRingCat.of k))).toGrp (Lie.vectorScheme G),
    Lie.RepresentsDilation G d → ∀ (δ : ToralDilation k p.rootDatum)
    {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X)
    (x : T ⟶ Lie.vectorScheme G), d.act t x ≫ χ = δ.baseAction.act t (x ≫ χ)

end Langlands.Ngo
