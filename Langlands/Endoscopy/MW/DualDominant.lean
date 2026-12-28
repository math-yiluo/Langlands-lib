import Langlands.Endoscopy.MW.DualFace
import Langlands.GroupScheme.HomConjugacy

/-! # Dominant representatives of cocharacters in the complex dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo

/-- A dominant representative in the pinned dual torus is unique, and
the stabilizer of its conjugacy class fixes its lattice vector. -/
def DualDominantStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0})
    (i : (Gm (Spec (CommRingCat.of ℂ))).toGrp ⟶ complexDual D),
    ∃ x : D.X, HomConjugate i (dualCocharacter D x) ∧
      (∀ j ∈ D.simple, 0 ≤ D.datum.coroot' j x) ∧
      (∀ y : D.X, HomConjugate i (dualCocharacter D y) →
        (∀ j ∈ D.simple, 0 ≤ D.datum.coroot' j y) → y = x) ∧
      ∀ a : basedAutomorphisms D.datum D.base,
        HomConjugate i (i ≫ (dualPinnedAction D a).asIso.hom) ↔ a.val.weightEquiv x = x

end Langlands.Endoscopy.MW
