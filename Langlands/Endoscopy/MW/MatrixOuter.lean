import Langlands.Stabilization.Elliptic.QuasiSplitRealization.OuterAction

/-! # The finite pinned action of a matrix normalizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Parameter

/-- The normalizer gives a finite locally constant action on the based root
datum. Its value is characterized by a lift in the same matrix coset. -/
def MatrixOuterStatement : Prop :=
  ∀ {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (R : MatrixRepresentation G (Fin n)), IsClosedSubgroup R →
    ∃ π : Subgroup.normalizer (R.rationalMatrix.range : Set (ComplexGL n)) →* p.basedRootDatumAut,
      Finite π.range ∧ IsOpen {x | π x = 1} ∧
      (∀ x, x.val ∈ R.rationalMatrix.range → π x = 1) ∧
      ∀ x a, π x = a ↔ ∃ g : rationalPoints G,
        Implements R (R.rationalMatrix g * x.val) (p.basedRootDatumAutLift a)

end Langlands.Endoscopy.MW
