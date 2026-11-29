import Langlands.GroupScheme.Descent.FpqcSchemeSolutionChartGluing

/-! # Chartwise descent of the group operations of a scheme solution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

universe u v

namespace Langlands.GroupScheme.Descent.SchemeSolution

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} {D : Datum p G}
  (s : SchemeSolution D) [Flat p] [Surjective p] [QuasiCompact p]

section

variable {U : Over B} (𝒰 : U.left.OpenCover.{v})

/-- The compatible unit section descends on each chart and glues. -/
def fpqcGlueOne : U ⟶ s.obj :=
  s.fpqcGlueRestriction 𝒰 (fun _ => 1) 1 (fun _ => MonObj.comp_one _)

/-- Inverting the restriction of a section on each pulled-back chart gives a descended map. -/
def fpqcGlueInv (f : U ⟶ s.obj) : U ⟶ s.obj :=
  s.fpqcGlueRestriction 𝒰 (fun i => (s.fpqcSectionEquiv _ (chartMap 𝒰 i ≫ f))⁻¹)
    (s.fpqcSectionEquiv U f)⁻¹ (by
      intro i
      change (Over.pullback p).map (chartMap 𝒰 i) ≫ (s.localSection f)⁻¹ =
        (s.localSection (chartMap 𝒰 i ≫ f))⁻¹
      rw [GrpObj.comp_inv, s.localSection_comp])

/-- Multiplying the restrictions of sections on each pulled-back chart gives a descended map. -/
def fpqcGlueMul (f g : U ⟶ s.obj) : U ⟶ s.obj :=
  s.fpqcGlueRestriction 𝒰
    (fun i => s.fpqcSectionEquiv _ (chartMap 𝒰 i ≫ f) *
      s.fpqcSectionEquiv _ (chartMap 𝒰 i ≫ g))
    (s.fpqcSectionEquiv U f * s.fpqcSectionEquiv U g) (by
      intro i
      change (Over.pullback p).map (chartMap 𝒰 i) ≫ (s.localSection f * s.localSection g) =
        s.localSection (chartMap 𝒰 i ≫ f) * s.localSection (chartMap 𝒰 i ≫ g)
      rw [MonObj.comp_mul, s.localSection_comp, s.localSection_comp])

@[simp] theorem localSection_fpqcGlueOne : s.localSection (s.fpqcGlueOne 𝒰) = 1 :=
  s.localSection_fpqcGlueRestriction 𝒰 _ _ _

@[simp] theorem localSection_fpqcGlueInv (f : U ⟶ s.obj) :
    s.localSection (s.fpqcGlueInv 𝒰 f) = (s.localSection f)⁻¹ :=
  s.localSection_fpqcGlueRestriction 𝒰 _ _ _

@[simp] theorem localSection_fpqcGlueMul (f g : U ⟶ s.obj) :
    s.localSection (s.fpqcGlueMul 𝒰 f g) = s.localSection f * s.localSection g :=
  s.localSection_fpqcGlueRestriction 𝒰 _ _ _

end

/-- The unit on the quotient, built on an affine cover of the base. -/
def fpqcOne : 𝟙_ (Over B) ⟶ s.obj :=
  s.fpqcGlueOne (𝟙_ (Over B)).left.affineCover

/-- Inversion on the quotient, built on an affine cover of the quotient. -/
def fpqcInv : s.obj ⟶ s.obj :=
  s.fpqcGlueInv s.obj.left.affineCover (𝟙 s.obj)

/-- Multiplication on the quotient, built on an affine cover of its relative square. -/
def fpqcMul : s.obj ⊗ s.obj ⟶ s.obj :=
  s.fpqcGlueMul (s.obj ⊗ s.obj).left.affineCover
    (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _)

@[simp] theorem localSection_comp_fpqcOne {U : Over B} (a : U ⟶ 𝟙_ (Over B)) :
    s.localSection (a ≫ s.fpqcOne) = 1 := by
  rw [s.localSection_comp, fpqcOne, s.localSection_fpqcGlueOne, MonObj.comp_one]

@[simp] theorem localSection_comp_fpqcInv {U : Over B} (a : U ⟶ s.obj) :
    s.localSection (a ≫ s.fpqcInv) = (s.localSection a)⁻¹ := by
  rw [s.localSection_comp, fpqcInv, s.localSection_fpqcGlueInv, GrpObj.comp_inv,
    ← s.localSection_comp, Category.comp_id]

@[simp] theorem localSection_comp_fpqcMul {U : Over B} (a : U ⟶ s.obj ⊗ s.obj) :
    s.localSection (a ≫ s.fpqcMul) =
      s.localSection (a ≫ CartesianMonoidalCategory.fst _ _) *
        s.localSection (a ≫ CartesianMonoidalCategory.snd _ _) := by
  rw [s.localSection_comp, fpqcMul, s.localSection_fpqcGlueMul, MonObj.comp_mul,
    ← s.localSection_comp, ← s.localSection_comp]

end Langlands.GroupScheme.Descent.SchemeSolution
