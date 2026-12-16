import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # Borel containment for the stabilizer of the pinned sum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- On geometric points, the stabilizer of the sum of the positive simple root
vectors belongs to the parabolic of the positive height cocharacter. -/
def PrincipalCentralizerBorelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ g : Lie.AffinePoints G k, adjoint G k g (principalPlus p) = principalPlus p →
      g ∈ (Dynamic.parabolic p.positiveGm).carrier _

end Langlands.Ngo
