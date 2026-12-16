import Langlands.Ngo.ToralWeylAction
import Langlands.Ngo.ToralIso

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u v v' z z'
namespace Langlands.Ngo

/-- Isomorphisms of root data intertwine the Weyl covers and preserve the discriminant
and regular opens. This includes all based automorphisms. -/
def ToralEquivarianceStatement : Prop :=
  ∀ (k : Type u) [CommRing k] (ι : Type v) (ι' : Type v') [Finite ι] [Finite ι']
    (X X' : Type u) (Y : Type z) (Y' : Type z')
    [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
    (P : RootDatum ι X Y) (Q : RootDatum ι' X' Y') (e : RootPairing.Equiv P Q),
    (toralSpaceIso k e).hom ≫ toralCover k P = toralCover k Q ≫ (toralBaseIso k e).hom ∧
    (∀ w : P.weylGroup, (toralSpaceIso k e).hom.left ≫ toralTranslate k P w =
      toralTranslate k Q (toralWeylEquiv e w) ≫ (toralSpaceIso k e).hom.left) ∧
    toralInvariantsEquiv k e (rootDiscriminant k P) = rootDiscriminant k Q ∧
    (toralBaseIso k e).hom.left ⁻¹ᵁ toralRegular k P = toralRegular k Q ∧
    (toralSpaceIso k e).hom.left ⁻¹ᵁ toralRegularSource k P = toralRegularSource k Q

end Langlands.Ngo
