import Langlands.AbelianScheme.ProjectiveLineChartGluing
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineOver

/-! # Translations of the projective line -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.ProjectiveSpace AlgebraicGeometry.ProjectiveLine

namespace Langlands.AbelianScheme.ProjectiveLineTranslation

/-- The sections `[1 + c z : z]` generate the unit ideal. -/
lemma span_range_pairSections_one_add_mul {X : Scheme.{u}} (c z : Γ(X, ⊤)) :
    Ideal.span (Set.range (pairSections (1 + c * z) z)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h₀ : 1 + c * z ∈ Ideal.span (Set.range (pairSections (1 + c * z) z)) :=
    Ideal.subset_span ⟨⟨0⟩, rfl⟩
  have h₁ : z ∈ Ideal.span (Set.range (pairSections (1 + c * z) z)) :=
    Ideal.subset_span ⟨⟨1⟩, rfl⟩
  simpa using Ideal.sub_mem _ h₀ (Ideal.mul_mem_left _ c h₁)

variable {S : Scheme.{u}} (s : Γ(S, ⊤))

/-- The translation `t ↦ [t + s : 1]` on the affine chart. -/
def translateAffine : 𝔸(PUnit.{u + 1}; S) ⟶ ProjectiveLine S :=
  homOfSections (𝔸(PUnit.{u + 1}; S) ↘ S)
    (pairSections (AffineSpace.coord S PUnit.unit + (𝔸(PUnit.{u + 1}; S) ↘ S).appTop s) 1)
    (span_range_pairSections_one _)

/-- The translation `z ↦ [1 + s z : z]` on the chart at infinity. -/
def translateInfinity : 𝔸(PUnit.{u + 1}; S) ⟶ ProjectiveLine S :=
  homOfSections (𝔸(PUnit.{u + 1}; S) ↘ S)
    (pairSections (1 + (𝔸(PUnit.{u + 1}; S) ↘ S).appTop s * AffineSpace.coord S PUnit.unit)
      (AffineSpace.coord S PUnit.unit))
    (span_range_pairSections_one_add_mul _ _)

lemma translateAffine_overlap :
    (𝔸(PUnit.{u + 1}; S).basicOpen (AffineSpace.coord S PUnit.unit)).ι ≫ translateAffine s =
      AffineSpace.homOfVector
        ((𝔸(PUnit.{u + 1}; S).basicOpen (AffineSpace.coord S PUnit.unit)).ι ≫
          𝔸(PUnit.{u + 1}; S) ↘ S)
        (fun _ ↦ Units.val (𝔸(PUnit.{u + 1}; S).basicOpenUnit (AffineSpace.coord S PUnit.unit))⁻¹) ≫
        translateInfinity s := by
  set U := 𝔸(PUnit.{u + 1}; S).basicOpen (AffineSpace.coord S PUnit.unit)
  set w := 𝔸(PUnit.{u + 1}; S).basicOpenUnit (AffineSpace.coord S PUnit.unit)
  set g₀ := 𝔸(PUnit.{u + 1}; S) ↘ S
  set v := AffineSpace.homOfVector (U.ι ≫ g₀) (fun _ ↦ (w⁻¹ : Γ(U, ⊤)ˣ).val)
  have hw : (w : Γ(U, ⊤)) = U.ι.appTop (AffineSpace.coord S PUnit.unit) := rfl
  have hv : v.appTop (g₀.appTop s) = U.ι.appTop (g₀.appTop s) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [translateAffine, translateInfinity, comp_homOfSections, comp_homOfSections]
  refine (homOfSections_eq_of_unit_mul _ w⁻¹ _
    (span_range_appTop_eq_top v (span_range_pairSections_one_add_mul _ _)) ?_).trans
    (homOfSections_congr (AffineSpace.homOfVector_over _ _).symm rfl)
  rintro ⟨i⟩
  fin_cases i
  · change v.appTop (1 + g₀.appTop s * AffineSpace.coord S PUnit.unit) =
      (w⁻¹ : Γ(U, ⊤)ˣ).val * U.ι.appTop (AffineSpace.coord S PUnit.unit + g₀.appTop s)
    rw [map_add, map_mul, map_one, hv, AffineSpace.homOfVector_appTop_coord, map_add, ← hw,
      mul_add, Units.inv_mul, mul_comm]
  · change v.appTop (AffineSpace.coord S PUnit.unit) = (w⁻¹ : Γ(U, ⊤)ˣ).val * U.ι.appTop 1
    rw [map_one, mul_one, AffineSpace.homOfVector_appTop_coord]

/-- **Translation of the projective line** by a global section `s` of the base: the morphism
`[x : y] ↦ [x + s y : y]` of `ℙ¹_S` over `S`, glued from `t ↦ t + s` on the affine chart and
`z ↦ [1 + s z : z]` on the chart at infinity. -/
def translate : ProjectiveLine S ⟶ ProjectiveLine S :=
  (exists_projectiveLine_glue S _ _ (translateAffine_overlap s)).choose

lemma affineChart_translate : affineChart S ≫ translate s = translateAffine s :=
  (exists_projectiveLine_glue S _ _ (translateAffine_overlap s)).choose_spec.1

lemma infinityChart_translate : infinityChart S ≫ translate s = translateInfinity s :=
  (exists_projectiveLine_glue S _ _ (translateAffine_overlap s)).choose_spec.2

/-- On points `[a : 1]`, the translation is `[a : 1] ↦ [a + s : 1]`. -/
@[reassoc]
lemma homOfSections_pairSections_one_translate {X : Scheme.{u}} (g : X ⟶ S) (a : Γ(X, ⊤)) :
    homOfSections g (pairSections a 1) (span_range_pairSections_one a) ≫ translate s =
      homOfSections g (pairSections (a + g.appTop s) 1) (span_range_pairSections_one _) := by
  rw [← homOfVector_comp_affineChart, Category.assoc, affineChart_translate, translateAffine,
    comp_homOfSections]
  refine homOfSections_congr (AffineSpace.homOfVector_over _ _) ?_
  rw [appTop_pairSections, map_add, map_one, AffineSpace.homOfVector_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]

/-- On points `[1 : b]`, the translation is `[1 : b] ↦ [1 + s b : b]`. -/
@[reassoc]
lemma homOfSections_one_pairSections_translate {X : Scheme.{u}} (g : X ⟶ S) (b : Γ(X, ⊤)) :
    homOfSections g (pairSections 1 b) (span_range_one_pairSections b) ≫ translate s =
      homOfSections g (pairSections (1 + g.appTop s * b) b)
        (span_range_pairSections_one_add_mul _ _) := by
  rw [← homOfVector_comp_infinityChart, Category.assoc, infinityChart_translate,
    translateInfinity, comp_homOfSections]
  refine homOfSections_congr (AffineSpace.homOfVector_over _ _) ?_
  rw [appTop_pairSections, map_add, map_one, map_mul, AffineSpace.homOfVector_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]

/-- The translation is a morphism over `S`. -/
@[reassoc (attr := simp)]
lemma translate_over : translate s ≫ ProjectiveLine S ↘ S = ProjectiveLine S ↘ S := by
  refine projectiveLine_hom_ext S ?_ ?_
  · rw [reassoc_of% affineChart_translate, translateAffine, homOfSections_over, affineChart_over]
  · rw [reassoc_of% infinityChart_translate, translateInfinity, homOfSections_over,
      infinityChart_over]

/-- The translation fixes the point at infinity. -/
@[reassoc (attr := simp)]
lemma infinity_translate : infinity S ≫ translate s = infinity S := by
  have h : infinity S = homOfSections (𝟙 S) (pairSections 1 0) (span_range_one_pairSections 0) :=
    homOfVector_comp_infinityChart (𝟙 S) 0
  rw [h, homOfSections_one_pairSections_translate]
  exact homOfSections_congr rfl (by rw [mul_zero, add_zero])

end Langlands.AbelianScheme.ProjectiveLineTranslation
