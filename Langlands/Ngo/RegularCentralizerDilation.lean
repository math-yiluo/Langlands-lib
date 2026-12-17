import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.KostantSection
import Langlands.Ngo.LieRegular
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.GroupScheme.SectionScaling

/-! # The dilation action on the regular centralizer -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

/-- The dilation of the split regular centralizer, characterized by the
comparison with the universal centralizer as in Ngô §2.2.3. -/
def RegularCentralizerDilationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ δ : ToralDilation k p.rootDatum,
      let b := Lie.adjointAction G
      let J := regularCentralizer b ε
      ∃! f : (baseChange χ.left).obj J ⟶ universalCentralizer b,
        IsSectionExtension b χ ε (lieRegular p b) f ∧
        ∃! σ : SchemeAction (Gm (Spec (CommRingCat.of k))).toGrp
            ((Over.map (toralBase k p.rootDatum).hom).obj J.X),
          IsSectionScaling b χ ε f (Lie.dilationAction G) δ.baseAction σ

end Langlands.Ngo
