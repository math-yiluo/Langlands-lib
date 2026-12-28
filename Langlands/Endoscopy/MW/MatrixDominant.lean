import Langlands.Endoscopy.MW.EndoscopicDescent
import Langlands.Endoscopy.MW.DualFace

/-! # Coordinating the pinned matrix model with a dual cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Generic Parameter Ngo LocalDuality

/-- A matrix cocharacter centralized by some lift of each Weil element
can be made dominant and Galois fixed in a pinned matrix realization. -/
def MatrixDominantStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) H)
    {W : Type} [Group W] (q : W → Gal(AlgebraicClosure F/F)), DenseRange q →
    ∀ (L : MatrixLGroup W), RealizesMatrixAction d q L →
    ∀ (i : MatrixRepresentation (Gm (Spec (CommRingCat.of ℂ))).toGrp (Fin L.n)),
    i.rationalMatrix.range ≤ L.dual →
    (∀ w, ∃ g, (g, w) ∈ L.group ∧ g ∈ Subgroup.centralizer (Set.range i.rationalMatrix)) →
    let D := pinningDatum d
    ∃ (R : MatrixRepresentation (complexDual D) (Fin L.n)) (x : D.X),
      IsClosedSubgroup R ∧ R.rationalMatrix.range = L.dual ∧
      R.restrict (dualCocharacter D x) = i ∧
      (∀ j ∈ D.simple, 0 ≤ D.datum.coroot' j x) ∧
      (∀ σ, (pinningStar d σ).val.weightEquiv x = x) ∧
      ∀ w, ∃ g, (g, w) ∈ L.group ∧
        Implements R g (dualPinnedAction D (pinningStar d (q w)))

end Langlands.Endoscopy.MW
