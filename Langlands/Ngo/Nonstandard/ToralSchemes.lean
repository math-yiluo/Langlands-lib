import Langlands.Ngo.Nonstandard.ToralComparison

/-! # The paired Cartan and characteristic spaces over a split affine base -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u i j y z

/-- The isomorphism of Cartan spaces contravariantly induced by the comparison. -/
def cartanIso (A : BasedDatum.{i,u,y}) (B : BasedDatum.{j,u,z}) {R : Type u} [CommRing R]
    (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X) :
    toralSpace R A.X ≅ toralSpace R B.X :=
  (algSpec (CommRingCat.of R)).mapIso (CommAlgCat.isoMk t).op

/-- The isomorphism of characteristic spaces induced by the invariant ring comparison. -/
def characteristicIso (A : BasedDatum.{i,u,y}) (B : BasedDatum.{j,u,z}) {R : Type u} [CommRing R]
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum) :
    toralBase R A.datum ≅ toralBase R B.datum :=
  (algSpec (CommRingCat.of R)).mapIso (CommAlgCat.isoMk c).op

/-- The paired quotient square and the corresponding regular opens. -/
def ToralSchemeComparisonStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (R : Type u) [CommRing R] : Prop :=
  IsUnit (firstIndex ψ : R) → IsUnit (secondIndex ψ : R) →
  ∃ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum),
    IdentifiesLinear ψ t ∧ RestrictsToInvariants A B t c ∧
    (cartanIso A B t).hom ≫ toralCover R B.datum =
      toralCover R A.datum ≫ (characteristicIso A B c).hom ∧
    (IsUnit (2 : R) → (characteristicIso A B c).hom.left ⁻¹ᵁ toralRegular R B.datum =
      toralRegular R A.datum)

end Langlands.Ngo.Nonstandard
