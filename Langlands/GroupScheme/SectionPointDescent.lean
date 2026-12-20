import Langlands.GroupScheme.SectionPointHom

/-! # Representing a section comparison given on test schemes -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer.SectionPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G : GroupScheme S} {C Z T : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}

/-- An operation from the stabilizer of the section representative to the
stabilizer of the given point, compatible with restriction and products. -/
structure Formula (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) where
  value {T : Over S} (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) : T ⟶ G.X
  natural {T R : Over S} (i : R ⟶ T) (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) (y : R ⟶ Z) (h : R ⟶ G.X)
    (hh : b.act h (y ≫ χ ≫ ε) = y ≫ χ ≫ ε) (hx : i ≫ x = y) (he : i ≫ g = h) :
    i ≫ value x g hg = value y h hh
  fixed {T : Over S} (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) : b.act (value x g hg) x = x
  mul {T : Over S} (x : T ⟶ Z) (g h : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
    (hh : b.act h (x ≫ χ ≫ ε) = x ≫ χ ≫ ε)
    (hgh : b.act (g * h) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    value x (g * h) hgh = value x g hg * value x h hh

namespace Formula

variable (F : Formula b χ ε)

private def universal (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) :=
  basePoint (Z := Z) (source b χ ε).X

private def arrow : (source b χ ε).X ⟶ (stabilizerGroup b).X :=
  let x := universal b χ ε
  let g := input b χ ε x (𝟙 _)
  let z := stabLift b (F.value x g (input_fixed x (𝟙 _))) x (F.fixed x g _)
  Over.homMk z.left (congrArg Over.Hom.left (stabLift_stabProj b _ _ _))

private theorem arrow_value (x : T ⟶ Z) (j : Over.mk x.left ⟶ (source b χ ε).X) :
    read (stabilizerHom b) x (j ≫ F.arrow) =
      F.value x (input b χ ε x j) (input_fixed _ _) := by
  let y := universal b χ ε
  let g := input b χ ε y (𝟙 _)
  let i := totalPoint (J := source b χ ε) x j
  have hx : i ≫ y = x := Over.OverMorphism.ext j.w
  have hg : i ≫ g = input b χ ε x j := by
    apply Over.OverMorphism.ext
    dsimp only [g]
    rw [Over.comp_left, input_left, input_left, Over.id_left, Category.id_comp]
    rfl
  rw [← F.natural i y g (input_fixed _ _) x _ _ hx hg]
  apply Over.OverMorphism.ext
  rw [output_left, Over.comp_left, Category.assoc, Over.comp_left]
  have h := congrArg Over.Hom.left (stabLift_stabGroup b (F.value y g (input_fixed _ _)) y
    (F.fixed y g _))
  exact congrArg (j.left ≫ ·) h

private abbrev groupStructure {R : Scheme.{u}} (H : GroupScheme R) : GrpObj H.X := inferInstance

local instance : GrpObj (stabilizerGroup b).X := groupStructure (stabilizerGroup b)

private theorem arrow_mul (x : T ⟶ Z) (j l : Over.mk x.left ⟶ (source b χ ε).X) :
    (j * l) ≫ F.arrow = (j ≫ F.arrow) * (l ≫ F.arrow) := by
  apply output_injective b x
  rw [map_mul, F.arrow_value, F.arrow_value, F.arrow_value]
  have h : b.act (input b χ ε x j * input b χ ε x l) (x ≫ χ ≫ ε) = x ≫ χ ≫ ε := by
    rw [← map_mul, input_fixed]
  have e := F.mul x _ _ (input_fixed x j) (input_fixed x l) h
  simp only [map_mul]
  exact e

/-- Evaluate on the universal point of the pullback of the section group. -/
def hom : source b χ ε ⟶ stabilizerGroup b := by
  haveI : IsMonHom F.arrow := Semidirect.isMonHom_of_mul_comp _ (by
    intro R j l
    exact F.arrow_mul (basePoint (Z := Z) R) j l)
  exact Grp.homMk F.arrow

theorem sectionAt_hom (x : T ⟶ Z) (g : T ⟶ G.X)
    (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    sectionAt b χ ε F.hom x g hg = F.value x g hg := by
  obtain ⟨j, rfl⟩ := input_surj x g hg
  rw [sectionAt_input]
  exact F.arrow_value x j

end Formula
end Langlands.GroupScheme.ActionStabilizer.SectionPoint
