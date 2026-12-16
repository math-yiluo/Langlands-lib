import Langlands.Ngo.Nonstandard.ToralSchemes
import Langlands.Ngo.ToralTransport

/-! # Paired equivariance of the Cartan and characteristic spaces -/

noncomputable section

open CategoryTheory
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u i j y z

/-- A compatible pair of automorphisms on the two character lattices acts compatibly
on the toral algebras and their rings of Weyl invariants. -/
def ToralTransportComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B)
    (R : Type*) [CommRing R] : Prop :=
  IsUnit (secondIndex ψ : R) →
  ∀ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum),
    IdentifiesLinear ψ t → RestrictsToInvariants A B t c →
  ∀ (a : A.datum.Aut) (b : B.datum.Aut),
    CompatibleSquare ψ ψ a.weightEquiv.toLinearMap b.weightEquiv.toLinearMap →
    (∀ f, toralTransport R A.datum a (t f) = t (toralTransport R B.datum b f)) ∧
    (∀ f, invariantTransport R A.datum a (c f) = c (invariantTransport R B.datum b f))

/-- The corresponding left actions on the schemes commute with the comparison.
The scheme action pulls functions back by the inverse automorphism. -/
def ToralEquivarianceStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (R : Type u) [CommRing R] : Prop :=
  IsUnit (secondIndex ψ : R) →
  ∀ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum),
    IdentifiesLinear ψ t → RestrictsToInvariants A B t c →
  ∀ (a : A.datum.Aut) (b : B.datum.Aut),
    CompatibleSquare ψ ψ a.weightEquiv.toLinearMap b.weightEquiv.toLinearMap →
    (toralSpaceTransport R A.datum a).asIso.hom ≫ (cartanIso A B t).hom =
      (cartanIso A B t).hom ≫ (toralSpaceTransport R B.datum b).asIso.hom ∧
    (toralBaseTransport R A.datum a).asIso.hom ≫ (characteristicIso A B c).hom =
      (characteristicIso A B c).hom ≫ (toralBaseTransport R B.datum b).asIso.hom

end Langlands.Ngo.Nonstandard
