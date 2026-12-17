import Langlands.Ngo.RegularOrbitGerbe
import Langlands.GroupScheme.SectionGerbeCoherence

/-! # Change of parameter in the regular adjoint quotient -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction

namespace Langlands.Ngo

/-- The Kostant neutralization of the regular quotient in the split case,
including compatibility with restriction over the toral base. -/
def RegularGerbeCoherenceStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
      ∃ (hU : b.IsInvariantOpen (lieRegular p b)) (hε : Set.range ε.left ⊆ lieRegular p b),
        letI := b.onInvariantOpen hU
        Nonempty (SectionGerbeCoherence b χ ε (openSubschemeι (lieRegular p b))
          (liftToOpen (lieRegular p b) ε hε))

end Langlands.Ngo
