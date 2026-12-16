import Langlands.Ngo.Nonstandard.ToralSchemes
import Langlands.Ngo.ToralDilation
import Langlands.Ngo.ToralScalarExtension

/-! # Change of coefficients and dilation in the paired quotient square -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u i j y z

/-- The comparison commutes with the canonical coefficient maps on the two rings.
This concerns the maps themselves, even without a tensor description of the invariant ring. -/
def ToralScalarComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B)
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  IsUnit (secondIndex ψ : S) →
  ∀ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum)
    (t' : toralAlgebra S B.X ≃ₐ[S] toralAlgebra S A.X)
    (c' : toralInvariants S B.datum ≃ₐ[S] toralInvariants S A.datum),
    IdentifiesLinear ψ t → RestrictsToInvariants A B t c →
    IdentifiesLinear ψ t' → RestrictsToInvariants A B t' c' →
    (∀ f, toralScalarMap R S A.X (t f) = t' (toralScalarMap R S B.X f)) ∧
    (∀ f, invariantScalarMap R S A.datum (c f) = c' (invariantScalarMap R S B.datum f))

/-- Dilation equivariance on both spaces, evaluated on arbitrary test schemes. -/
def ToralDilationComparisonStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (R : Type u) [CommRing R] : Prop :=
  IsUnit (secondIndex ψ : R) →
  ∀ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum),
    IdentifiesLinear ψ t → RestrictsToInvariants A B t c →
  ∀ (d₁ : ToralDilation R A.datum) (d₂ : ToralDilation R B.datum)
    {T : Over (Spec (CommRingCat.of R))} (a : T ⟶ (Gm (Spec (CommRingCat.of R))).X),
    (∀ x : T ⟶ toralSpace R A.X,
      d₁.spaceAction.act a x ≫ (cartanIso A B t).hom =
        d₂.spaceAction.act a (x ≫ (cartanIso A B t).hom)) ∧
    (∀ x : T ⟶ toralBase R A.datum,
      d₁.baseAction.act a x ≫ (characteristicIso A B c).hom =
        d₂.baseAction.act a (x ≫ (characteristicIso A B c).hom))

end Langlands.Ngo.Nonstandard
