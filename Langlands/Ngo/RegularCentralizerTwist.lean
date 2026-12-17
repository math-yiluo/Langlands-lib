import Langlands.Ngo.RegularCentralizerComparison
import Langlands.GroupScheme.SectionTorsorTwist
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Twisting adjoint quotient objects by regular centralizer torsors -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- The object construction of Ngô §2.2 with the adjoint action on the full
Lie scheme. One comparison works simultaneously for every parameter and torsor. -/
def RegularCentralizerTwistStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
      letI b : ModObj G.X (Lie.vectorScheme G) := Lie.adjointAction G
      ∃ f : (baseChange χ.left).obj (regularCentralizer b ε) ⟶ universalCentralizer b,
        IsSectionExtension b χ ε (lieRegular p b) f ∧
        ∀ {T : Over (Spec (CommRingCat.of k))} (c : T ⟶ toralBase k p.rootDatum)
          (Q : FppfTorsor ((baseChange c.left).obj (regularCentralizer b ε)))
          (A : QuotientObject.Fiber G (Lie.vectorScheme G) T),
          OverParameter χ (𝟙 _) c A → Nonempty (SectionTorsorTwist χ ε f c Q A)

end Langlands.Ngo
