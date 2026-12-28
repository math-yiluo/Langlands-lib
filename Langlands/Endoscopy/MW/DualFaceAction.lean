import Langlands.Endoscopy.MW.DualFace
import Langlands.Endoscopy.MW.MatrixOuter

/-! # Restriction of the pinned matrix action to a standard dual Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo Parameter LocalDuality

/-- In the coordinates of the standard face, a pinned matrix lift fixing
its defining cocharacter realizes the Levi action up to a Levi correction. -/
def DualFaceActionStatement : Prop :=
  ∀ {F K : Type} [Field F] [Field K] [Algebra F K]
    {p r : DiagramPinned F K} {ν : p.datum.Y} (f : DiagramStandardFace p r ν)
    (x : p.datum.X) (j : complexDual r.datum ⟶ complexDual p.datum), IsClosedSubgroup j →
    (Dynamic.centralizer (dualCocharacter p.datum x)).IsRepresentedBy j →
    (∀ t : DualTorus r.datum, dualSection r.datum t ≫ j.hom.hom =
      dualSection p.datum (t.comp f.push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative)) →
    ∀ {n : ℕ} (R : MatrixRepresentation (complexDual p.datum) (Fin n)), IsClosedSubgroup R →
    let S := R.restrict j
    let A := Set.range (R.restrict (dualCocharacter p.datum x)).rationalMatrix
    IsClosedSubgroup S ∧ S.rationalMatrix.range = R.rationalMatrix.range ⊓ Subgroup.centralizer A ∧
    ∀ (σ : Gal(K/F)), (pinningStar p.pin σ).val.weightEquiv x = x →
    ∀ (g : ComplexGL n), Implements R g (dualPinnedAction p.datum (pinningStar p.pin σ)) →
      g ∈ Subgroup.centralizer A ∧ ∃ y : rationalPoints (complexDual r.datum),
        Implements S (S.rationalMatrix y * g) (dualPinnedAction r.datum (pinningStar r.pin σ))

end Langlands.Endoscopy.MW
