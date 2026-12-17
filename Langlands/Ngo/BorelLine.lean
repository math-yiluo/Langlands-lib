import Langlands.Ngo.GoodCharacteristic
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Generic stabilizers on affine lines in the Lie algebra of a Borel -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Filter

namespace Langlands.Ngo

/-- Through every point of the Lie algebra of a Borel, some affine linear
family in it has rational stabilizers contained in the Borel off a finite set. -/
def BorelLineStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ {B : GroupScheme (Spec (CommRingCat.of k))} (j : B ⟶ G), IsBorelSubgroup j →
    ∀ X ∈ (SubgroupFunctor.range j).lie k,
      ∃ Y ∈ (SubgroupFunctor.range j).lie k, ∀ᶠ c : k in cofinite,
        ∀ g : Lie.AffinePoints G k, adjoint G k g (X + c • Y) = X + c • Y →
          g ∈ (SubgroupFunctor.range j).carrier _

end Langlands.Ngo

#check Langlands.Ngo.BorelLineStatement
#print Langlands.Ngo.BorelLineStatement
#print axioms Langlands.Ngo.BorelLineStatement
