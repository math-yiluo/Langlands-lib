import Langlands.Ngo.LieRegularSemisimple
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Dilation on the universal centralizer and the regular loci -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

/-- Dilation preserves the group component of the universal centralizer,
the dimension of the schematic stabilizer and the two regular opens. -/
def LieLocusDilationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    let d := Lie.dilationAction G
    (∃! a : SchemeAction (Gm (Spec (CommRingCat.of k))).toGrp (stab b),
      ∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X)
        (i : T ⟶ stab b), a.act t i ≫ stabGroup b = i ≫ stabGroup b ∧
          a.act t i ≫ stabProj b = d.act t (i ≫ stabProj b)) ∧
    (∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X)
      (x : T ⟶ Lie.vectorScheme G) (z : T.left),
      topologicalKrullDim ((stabProj b).left.fiber ((d.act t x).left z)) =
        topologicalKrullDim ((stabProj b).left.fiber (x.left z))) ∧
    d.IsInvariantOpen (lieRegular p b) ∧
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
      d.IsInvariantOpen (lieRegularSemisimple p χ)

end Langlands.Ngo
