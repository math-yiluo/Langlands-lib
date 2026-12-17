import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.KostantSection
import Langlands.Ngo.LieRegular
import Langlands.GroupScheme.SectionExtensionEquivariance

/-! # Regular centralizers for split pinned groups -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- Ngô, Lemma 2.1.1, for a split pinned group with its characteristic map
and Kostant section. The comparison is specified by conjugation on the regular open. -/
def RegularCentralizerComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
      Smooth (regularCentralizer b ε).X.hom ∧ IsCommMonObj (regularCentralizer b ε).X ∧
      Smooth (fibreGroup b (openSubschemeι (lieRegular p b))).X.hom ∧
      IsCommMonObj (fibreGroup b (openSubschemeι (lieRegular p b))).X ∧
      (∃! f : (baseChange χ.left).obj (regularCentralizer b ε) ⟶ universalCentralizer b,
        IsSectionExtension b χ ε (lieRegular p b) f) ∧
      ∀ f : (baseChange χ.left).obj (regularCentralizer b ε) ⟶ universalCentralizer b,
        IsSectionExtension b χ ε (lieRegular p b) f → IsEquivariantExtension b χ ε f

end Langlands.Ngo
