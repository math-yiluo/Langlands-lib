import Langlands.GroupScheme.ConnectedFamilies
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Reductive.Semisimple
import Langlands.Ngo.GoodCharacteristic
import Mathlib.Topology.KrullDimension

/-! # Connected families in a regular Lie centralizer -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo

/-- Every rational point of a regular centralizer over an algebraically
closed field can be joined to a central point by finitely many connected
families inside the centralizer. -/
def RegularCentralizerPathsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ (X : lieKernel G k) {H : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G),
      (Lie.elementCentralizer G X).IsRepresentedBy i →
      topologicalKrullDim H.X.left = (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) →
      ∀ g : Lie.AffinePoints G k, g ∈ (Lie.elementCentralizer G X).carrier _ →
        ∃ z : Lie.AffinePoints G k, z ∈ (center G).carrier _ ∧
          (Lie.elementCentralizer G X).JoinedByFamilies g z

end Langlands.Ngo

#check Langlands.Ngo.RegularCentralizerPathsStatement
#print axioms Langlands.Ngo.RegularCentralizerPathsStatement
