import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.Endoscopy.MW.DualComparison

/-! # The complex dual of a standard Levi inside the ambient dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo

/-- A character of the original torus regarded as a cocharacter of the dual group. -/
def dualCocharacter (D : BasedDatum.{0,0,0}) (x : D.X) :
    (Gm (Spec (CommRingCat.of ℂ))).toGrp ⟶ complexDual D :=
  CommGroupScheme.groupHom (cocharEquiv ℂ D.datum.flip x) ≫ dualTorusInclusion D

/-- The canonical complex dual of the standard Levi represents the full
cocharacter centralizer, with the prescribed map of maximal tori. -/
def DualFaceStatement : Prop :=
  ∀ {F K : Type} [Field F] [Field K] [Algebra F K]
    {p r : DiagramPinned F K} {ν : p.datum.Y} (f : DiagramStandardFace p r ν)
    (x : p.datum.X), (∀ i, p.datum.datum.coroot' i x = 0 ↔ p.datum.datum.root' i ν = 0) →
    ∃ (j : complexDual r.datum ⟶ complexDual p.datum)
      (e : (complexPin r.datum).torus ≅ (complexPin p.datum).torus),
      IsClosedSubgroup j ∧ (Dynamic.centralizer (dualCocharacter p.datum x)).IsRepresentedBy j ∧
      dualTorusInclusion r.datum ≫ j = CommGroupScheme.groupHom e.hom ≫ dualTorusInclusion p.datum ∧
      (∀ y : r.datum.Y, e.inv ≫ charOf ℂ y = charOf ℂ (f.push y)) ∧
      ∀ t : DualTorus r.datum, dualSection r.datum t ≫ j.hom.hom =
        dualSection p.datum (t.comp f.push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative)

end Langlands.Endoscopy.MW
