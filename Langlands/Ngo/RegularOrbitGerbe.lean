import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.KostantSection
import Langlands.Ngo.LieRegular
import Langlands.GroupScheme.SectionOrbitGerbe

/-! # Fibrewise neutrality of the regular adjoint quotient -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction

namespace Langlands.Ngo

/-- For the split form, the Kostant section neutralizes each fibre of
the regular quotient with group the pullback of the regular centralizer. -/
def RegularOrbitGerbeStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
      ∃ (hU : b.IsInvariantOpen (lieRegular p b)) (hε : Set.range ε.left ⊆ lieRegular p b),
        letI := b.onInvariantOpen hU
        ∀ {T : Over (Spec (CommRingCat.of k))} (c : T ⟶ toralBase k p.rootDatum),
          NeutralOverParameter b χ ε (openSubschemeι (lieRegular p b))
            (liftToOpen (lieRegular p b) ε hε) c

end Langlands.Ngo
