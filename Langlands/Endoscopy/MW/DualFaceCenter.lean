import Langlands.Endoscopy.MW.DualFace
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.Endoscopy.Generic.Parameter

/-! # The full center of a dual cocharacter centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo Parameter Multiplicative

/-- The center of the commutant is cut out in the dual torus by the
coroots vanishing on the character. For a dominant character it suffices
to test the simple ones, even on disconnected parts of the center. -/
def DualFaceCenterStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) (x : D.X) {n : ℕ}
    (R : MatrixRepresentation (complexDual D) (Fin n)), IsClosedSubgroup R →
    let i := R.restrict (dualCocharacter D x)
    let H := R.rationalMatrix.range ⊓ Subgroup.centralizer (Set.range i.rationalMatrix)
    let f := R.rationalMatrix.comp (dualSection D)
    (∀ g : ComplexGL n, g ∈ H ⊓ Subgroup.centralizer (H : Set (ComplexGL n)) ↔
      ∃ z : DualTorus D, f z = g ∧
        ∀ a, D.datum.coroot' a x = 0 → z (ofAdd (D.datum.coroot a)) = 1) ∧
    ((∀ a ∈ D.simple, 0 ≤ D.datum.coroot' a x) →
      ∀ g : ComplexGL n, g ∈ H ⊓ Subgroup.centralizer (H : Set (ComplexGL n)) ↔
        ∃ z : DualTorus D, f z = g ∧
          ∀ a ∈ D.simple, D.datum.coroot' a x = 0 → z (ofAdd (D.datum.coroot a)) = 1)

end Langlands.Endoscopy.MW
