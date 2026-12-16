import Langlands.GroupScheme.Loop.Framed
import Langlands.AbelianScheme.KernelBaseChange

/-! # Identifying loops with sections over the puncture -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

section

variable {S : Scheme.{u}} (G : GroupScheme S) {D Z : Over S} (j : Z ⟶ D)

/-- The sections of a base changed group over `j` are its original `Z`-points. -/
def sectionsEquiv :
    (Over.mk j.left ⟶ ((baseChange D.hom).obj G).X) ≃* (Z ⟶ G.X) :=
  (baseChangePointsEquiv D.hom G (Over.mk j.left)).trans
    (G.points.mapIso (Over.isoMk (Iso.refl Z.left)
      ((Category.id_comp _).trans (Over.w j)) :
        Z ≅ (Over.map D.hom).obj (Over.mk j.left)).op).groupIsoToMulEquiv

theorem sectionsEquiv_left (x : Over.mk j.left ⟶ ((baseChange D.hom).obj G).X) :
    (sectionsEquiv G j x).left = x.left ≫ pullback.fst G.X.hom D.hom := by
  change 𝟙 Z.left ≫ (x.left ≫ pullback.fst G.X.hom D.hom) = _
  exact Category.id_comp _

theorem sectionsEquiv_symm_fst (x : Z ⟶ G.X) :
    ((sectionsEquiv G j).symm x).left ≫ pullback.fst G.X.hom D.hom = x.left := by
  rw [← sectionsEquiv_left, MulEquiv.apply_symm_apply]

end

variable {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    (A : CommAlgCat.{u} k)

/-- Sections on the disc. -/
abbrev positiveEquiv :
    (Over.mk (𝟙 (discSpec A).left) ⟶ (discGroup G A).X) ≃* (positive G).obj A :=
  sectionsEquiv G (𝟙 (discSpec A))

/-- Sections on the puncture. -/
abbrev loopEquiv :
    (Over.mk (puncture A).left ⟶ (discGroup G A).X) ≃* (loop G).obj A :=
  sectionsEquiv G (puncture A)

/-- The structural map to the base in the slice category. -/
def toDisc {T : Scheme.{u}} (Z : Over T) : Z ⟶ Over.mk (𝟙 T) :=
  Over.homMk Z.hom (Category.comp_id _)

theorem restrict_positive (s : Over.mk (𝟙 (discSpec A).left) ⟶ (discGroup G A).X) :
    loopEquiv G A (toDisc _ ≫ s) = (inclusion G).app A (positiveEquiv G A s) := by
  change sectionsEquiv G (puncture A) _ = puncture A ≫ sectionsEquiv G (𝟙 (discSpec A)) s
  apply Over.OverMorphism.ext
  rw [sectionsEquiv_left, Over.comp_left, Over.comp_left, sectionsEquiv_left]
  exact Category.assoc _ _ _

end Langlands.GroupScheme.Loop
