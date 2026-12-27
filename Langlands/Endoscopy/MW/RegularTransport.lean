import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Transport of semisimplicity and strong regularity -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

/-- Intertwining the twisted adjoint automorphisms identifies the semisimple
and strongly regular loci. It transports the actual centralizer inclusion. -/
def RegularTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    (α : G ≅ G) (β : H ≅ H) (E : G ≅ H) (x : rationalPoints G) (y : rationalPoints H),
    adjointAt α x ≪≫ E = E ≪≫ adjointAt β y →
      (TwistedSemisimple α x ↔ TwistedSemisimple β y) ∧
      (∀ {Z : GroupScheme (Spec (CommRingCat.of F))} (i : Z ⟶ G),
        (endomorphismFixedSubgroup (adjointAt α x).hom).IsRepresentedBy i ↔
        (endomorphismFixedSubgroup (adjointAt β y).hom).IsRepresentedBy (i ≫ E.hom)) ∧
      (Nonempty (SemisimpleModel α x) ↔ Nonempty (SemisimpleModel β y)) ∧
      (Nonempty (RegularModel α x) ↔ Nonempty (RegularModel β y))

end Langlands.Endoscopy.MW
