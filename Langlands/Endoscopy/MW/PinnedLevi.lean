import Langlands.Endoscopy.MW.Parabolic
import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The rational Levi of a dominant dual cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open LocalDuality Weighted TransferFactor

/-- A fixed dominant cocharacter of the dual group picks out a rational
standard Levi with precisely the indicated dual roots, including the case
of a central cocharacter. -/
def PinnedLeviStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (p : DiagramPinned F K), p.RationalChamber → ∀ x : p.datum.X,
    (∀ i ∈ p.datum.simple, 0 ≤ p.datum.datum.coroot' i x) →
    (∀ σ : Gal(K/F), (pinningStar p.pin σ).val.weightEquiv x = x) →
    ∃ ν : p.datum.Y, (∀ i ∈ p.datum.simple, 0 ≤ p.datum.datum.root' i ν) ∧
      (∀ σ : Gal(K/F), (pinningStar p.pin σ).val.coweightEquiv ν = ν) ∧
      (∀ i, p.datum.datum.coroot' i x = 0 ↔ p.datum.datum.root' i ν = 0) ∧
      ∃ A : LeviSpace (Iso.refl p.group), A.origin.z = 1 ∧ IsQuasiSplit A.M ∧
        ∃ (_ : IsAffineHom A.M.X.hom) (_ : LocallyOfFiniteType A.M.X.hom)
          (q : GaloisPinningData F K A.M), IsRationalSplitting q ∧
          ∃ f : DiagramStandardFace p { group := A.M, pin := q } ν, f.incl = A.m ∧
            (Dynamic.parabolic (CommGroupScheme.groupHom f.cochar ≫ p.pin.inclusion)).IsRepresentedBy A.i

end Langlands.Endoscopy.MW
