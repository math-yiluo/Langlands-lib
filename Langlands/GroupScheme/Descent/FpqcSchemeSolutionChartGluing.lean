import Langlands.GroupScheme.Descent.FpqcSchemeSolutionSections
import Langlands.GroupScheme.Descent.SchemeSolutionGroup
import Mathlib.AlgebraicGeometry.Gluing

/-! # Gluing descended sections on open charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v

namespace Langlands.GroupScheme.Descent.SchemeSolution

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} {D : Datum p G}
  (s : SchemeSolution D) [Flat p] [Surjective p] [QuasiCompact p]

section

variable {U : Over B} (𝒰 : U.left.OpenCover.{v})

/-- A chart with its structure morphism to the common base. -/
abbrev chart (i : 𝒰.I₀) : Over B := Over.mk (𝒰.f i ≫ U.hom)

/-- A chart inclusion in the slice over the common base. -/
abbrev chartMap (i : 𝒰.I₀) : chart 𝒰 i ⟶ U := Over.homMk (𝒰.f i) rfl

/-- The scheme-theoretic overlap of two charts, viewed over the common base. -/
abbrev chartOverlap (i j : 𝒰.I₀) : Over B :=
  Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ U.hom)

/-- The first projection of the chart overlap. -/
abbrev chartOverlapFst (i j : 𝒰.I₀) : chartOverlap 𝒰 i j ⟶ chart 𝒰 i :=
  Over.homMk (pullback.fst (𝒰.f i) (𝒰.f j)) rfl

/-- The second projection of the chart overlap. -/
abbrev chartOverlapSnd (i j : 𝒰.I₀) : chartOverlap 𝒰 i j ⟶ chart 𝒰 j :=
  Over.homMk (pullback.snd (𝒰.f i) (𝒰.f j)) (pullback.condition_assoc _).symm

theorem chartOverlap_condition (i j : 𝒰.I₀) :
    chartOverlapFst 𝒰 i j ≫ chartMap 𝒰 i = chartOverlapSnd 𝒰 i j ≫ chartMap 𝒰 j :=
  Over.OverMorphism.ext (by exact pullback.condition)

variable (x : ∀ i, sectionSubgroup (D := D) (chart 𝒰 i))

/-- Agreement on the pulled-back overlap implies agreement after chartwise descent. -/
theorem fpqcSectionDesc_overlap (i j : 𝒰.I₀)
    (h : (Over.pullback p).map (chartOverlapFst 𝒰 i j) ≫ (x i).val =
      (Over.pullback p).map (chartOverlapSnd 𝒰 i j) ≫ (x j).val) :
    pullback.fst (𝒰.f i) (𝒰.f j) ≫ (s.fpqcSectionDesc (x i)).left =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (s.fpqcSectionDesc (x j)).left := by
  have h' : chartOverlapFst 𝒰 i j ≫ s.fpqcSectionDesc (x i) =
      chartOverlapSnd 𝒰 i j ≫ s.fpqcSectionDesc (x j) := by
    apply s.fpqcLocalSection_injective
    simpa only [localSection_comp, localSection_fpqcSectionDesc] using h
  exact congrArg Over.Hom.left h'

variable (h : ∀ i j, (Over.pullback p).map (chartOverlapFst 𝒰 i j) ≫ (x i).val =
  (Over.pullback p).map (chartOverlapSnd 𝒰 i j) ≫ (x j).val)

/-- Glue the descended chart maps to a morphism over the base. -/
def fpqcGlueSections : U ⟶ s.obj :=
  Over.homMk (𝒰.glueMorphisms (fun i => (s.fpqcSectionDesc (x i)).left)
    (fun i j => s.fpqcSectionDesc_overlap 𝒰 x i j (h i j))) (by
    apply 𝒰.hom_ext
    intro i
    simp only [𝒰.ι_glueMorphisms_assoc, Over.w]
    rfl)

@[reassoc (attr := simp)] theorem chartMap_fpqcGlueSections (i : 𝒰.I₀) :
    chartMap 𝒰 i ≫ s.fpqcGlueSections 𝒰 x h = s.fpqcSectionDesc (x i) := by
  apply Over.OverMorphism.ext
  change 𝒰.f i ≫ 𝒰.glueMorphisms (fun j => (s.fpqcSectionDesc (x j)).left)
    (fun j k => s.fpqcSectionDesc_overlap 𝒰 x j k (h j k)) =
      (s.fpqcSectionDesc (x i)).left
  exact 𝒰.ι_glueMorphisms (fun j => (s.fpqcSectionDesc (x j)).left)
    (fun j k => s.fpqcSectionDesc_overlap 𝒰 x j k (h j k)) i

/-- The glued map is determined by its base-changed restrictions to the charts. -/
theorem fpqcGlueSections_unique (f : U ⟶ s.obj)
    (hf : ∀ i, s.localSection (chartMap 𝒰 i ≫ f) = (x i).val) :
    f = s.fpqcGlueSections 𝒰 x h := by
  apply Over.OverMorphism.ext
  apply 𝒰.hom_ext
  intro i
  have hi : chartMap 𝒰 i ≫ f = chartMap 𝒰 i ≫ s.fpqcGlueSections 𝒰 x h := by
    apply s.fpqcLocalSection_injective
    simpa only [chartMap_fpqcGlueSections, localSection_fpqcSectionDesc] using hf i
  exact congrArg Over.Hom.left hi

end

section

variable {U : Over B} (𝒰 : U.left.OpenCover.{v})
  (x : ∀ i, sectionSubgroup (D := D) (chart 𝒰 i)) (y : sectionSubgroup (D := D) U)
  (hy : ∀ i, (Over.pullback p).map (chartMap 𝒰 i) ≫ y.val = (x i).val)

omit [Flat p] [Surjective p] [QuasiCompact p] in
include hy in
/-- Restrictions of a single section agree on the pulled-back chart overlaps. -/
theorem sectionRestriction_overlap (i j : 𝒰.I₀) :
    (Over.pullback p).map (chartOverlapFst 𝒰 i j) ≫ (x i).val =
      (Over.pullback p).map (chartOverlapSnd 𝒰 i j) ≫ (x j).val := by
  rw [← hy i, ← hy j, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, chartOverlap_condition]

/-- Descend a compatible section on the individual charts and glue the descended maps. -/
def fpqcGlueRestriction : U ⟶ s.obj :=
  s.fpqcGlueSections 𝒰 x (sectionRestriction_overlap 𝒰 x y hy)

@[simp] theorem localSection_fpqcGlueRestriction :
    s.localSection (s.fpqcGlueRestriction 𝒰 x y hy) = y.val := by
  have h : s.fpqcSectionDesc y = s.fpqcGlueRestriction 𝒰 x y hy := by
    apply s.fpqcGlueSections_unique
    intro i
    simpa only [localSection_comp, localSection_fpqcSectionDesc] using hy i
  rw [← h, s.localSection_fpqcSectionDesc]

end

end Langlands.GroupScheme.Descent.SchemeSolution
