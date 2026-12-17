import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.RegularCentralizerConnected
import Langlands.Ngo.KostantSection

/-! # The centre map to the regular centralizer on the characteristic base -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.Descent

namespace Langlands.Ngo

/-- The canonical map from the centre over the characteristic base to `J`
agrees with the stabilizer maps and surjects on components in each
geometric fibre. For connected centre all these fibres are connected. -/
def KostantCentralizerComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∃ hb : center G ≤ b.kernel, ∀ {Z : GroupScheme (Spec (CommRingCat.of k))}
      (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z),
      let C := toralBase k p.rootDatum
      let f : (GroupScheme.baseChange C.hom).obj Z ⟶ regularCentralizer b ε :=
        centerToRegularCentralizer b ε z hz hb
      f ≫ regularCentralizerInclusion b ε = (GroupScheme.baseChange C.hom).map z ∧
      (∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ C),
        (GroupScheme.baseChange a.left).map f ≫
          (pullbackComparison ε.left a.left (a ≫ ε).left rfl (universalCentralizer b)).hom =
        (pullbackComparison C.hom a.left T.hom a.w Z).hom ≫ centerToFibre b (a ≫ ε) z hz hb) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
        (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ C),
        Function.Surjective (centerToFibreComponents b (a ≫ ε) z hz hb) ∧
        Function.Surjective ((GroupScheme.baseChange a.left).map f).hom.hom.left.continuous.connectedComponentsMap ∧
        (ConnectedSpace Z.X.left →
          ConnectedSpace (fibreGroup b (a ≫ ε)).X.left ∧
          ConnectedSpace ((GroupScheme.baseChange a.left).obj (regularCentralizer b ε)).X.left)

end Langlands.Ngo

#check Langlands.Ngo.KostantCentralizerComponentsStatement
#print Langlands.Ngo.KostantCentralizerComponentsStatement
#print axioms Langlands.Ngo.KostantCentralizerComponentsStatement
