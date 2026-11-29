import Langlands.AlgebraicGeometry.Picard.VerticalCartierIdeal
import Langlands.AlgebraicGeometry.Picard.SectionZeroIdealDual
import Langlands.AlgebraicGeometry.Modules.LineBundlePrincipalSectionExtension
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_of_pullback_iso_unit

/-! # Line bundles trivial on a principal open containing the generic fibre -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Langlands.SchemeModule

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.VerticalLineBundle

open CartierIdealStalks SectionZeroIdeal VerticalCartierIdeal
open Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

private theorem regular_of_genericPoint [IsIntegral Y] (L : LineBundle Y) (t : L.sections)
    (h : genericPoint Y ∉ (zeroIdeal L t).support) : IsRegularSection L t := by
  apply isRegularSection_of_local
  intro y
  obtain ⟨V, hyV, b, hb⟩ := exists_affine_frame L y
  let a := frameEquiv hb (res L t V.1)
  have ha : res L t V.1 = a • b := by
    apply (frameEquiv hb).injective
    rw [frameEquiv_smul]
  have hη := (genericPoint_specializes y).mem_open V.1.isOpen hyV
  have ha₀ : a ≠ 0 := by
    intro h₀
    have ht := stalkIdeal_eq_top_of_not_mem (zeroIdeal L t) h
    rw [stalkIdeal_eq (zeroIdeal L t) (genericPoint Y) V hη,
      zeroIdeal_ideal_of_frame L t V hb a ha, h₀, Ideal.span_singleton_zero, Ideal.map_bot] at ht
    exact bot_ne_top ht
  let : Nonempty V.1 := ⟨⟨y, hyV⟩⟩
  exact ⟨V, b, a, hyV, hb, ha, (isSMulRegular_iff_right_eq_zero_of_smul).mpr fun _ e ↦
    (mul_eq_zero.mp e).resolve_left ha₀⟩

/-- Clearing denominators of a frame on a principal open gives a global section
whose zero ideal is supported in the complement. -/
theorem exists_section_of_basicOpen_trivial [CompactSpace Y] [QuasiSeparatedSpace Y]
    (L : LineBundle Y) (f : Γ(Y, ⊤))
    (h : Nonempty (((LineBundle.pullback (Y.basicOpen f).ι).obj L).obj ≅
      SheafOfModules.unit (Y.basicOpen f).toScheme.ringCatSheaf)) :
    ∃ t : L.sections, ∀ y ∈ Y.basicOpen f, y ∉ (zeroIdeal L t).support := by
  let D := Y.basicOpen f
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit D h.some
  obtain ⟨n, t, ht⟩ := PrincipalSectionExtension.exists_global L f b
  refine ⟨t, fun y hy ↦ ?_⟩
  obtain ⟨V, hV, hyV, hVD⟩ := exists_isAffineOpen_mem_and_subset hy
  let U : Y.affineOpens := ⟨V, hV⟩
  have hle : V ≤ D := hVD
  let fD : Γ(Y, D) := Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op f
  let a : Γ(Y, V) := Y.presheaf.map (homOfLE hle).op fD
  let c : Γ(L.obj, V) := L.obj.presheaf.map (homOfLE hle).op b
  have hc : Scheme.Modules.IsFrameOn c V := (hb.map (homOfLE hle)).mono hle
  have htD : res L t D = fD ^ n • b := ht
  have ht' : res L t V = a ^ n • c := by
    rw [← res_map t hle, htD, Scheme.Modules.map_smul, map_pow]
  have hau : IsUnit a := (Y.toRingedSpace.isUnit_res_basicOpen f).map
    (Y.presheaf.map (homOfLE hle).op).hom
  rw [mem_support_iff_of_mem (U := U) hyV, zeroIdeal_ideal_of_frame L t U hc (a ^ n) ht',
    Ideal.span_singleton_eq_top.mpr (hau.pow n)]
  simpa using (show y ∈ U.1 from hyV)

/-- If a line bundle is trivial on a principal open containing the entire generic fibre,
it comes by pullback from its restriction to the section. -/
def VerticalLineBundleStatement : Prop :=
  ∀ {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (q : Y ⟶ X) [Flat q] [GeometricallyIntegral q] [UniversallyOpen q]
    (s : X ⟶ Y), s ≫ q = 𝟙 X →
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    (∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) →
    ∀ (L : LineBundle Y) (f : Γ(Y, ⊤)),
    (∀ y : Y, q y = genericPoint X → y ∈ Y.basicOpen f) →
    Nonempty (((LineBundle.pullback (Y.basicOpen f).ι).obj L).obj ≅
      SheafOfModules.unit (Y.basicOpen f).toScheme.ringCatSheaf) →
    Nonempty (L.obj ≅ ((LineBundle.pullback (q ≫ s)).obj L).obj)

/-- Pullback from the section follows from descent of the zero ideal of a
denominator-cleared frame. -/
theorem nonempty_iso_pullback_section : VerticalLineBundleStatement.{u} := by
  intro X Y _ _ _ _ _ _ q _ _ _ s hs hX hY L f hf h
  obtain ⟨t, ht⟩ := exists_section_of_basicOpen_trivial L f h
  let I := zeroIdeal L t
  have hgen : ∀ y : Y, q y = genericPoint X → y ∉ I.support :=
    fun y hy ↦ ht y (hf y hy)
  have hη : genericPoint Y ∉ I.support :=
    hgen _ (PrimeDivisor.map_genericPoint_eq q)
  have hr := regular_of_genericPoint L t hη
  let M := (LineBundle.pullback (q ≫ s)).obj L
  let v := SectionZeroIdeal.pullbackSection (q ≫ s) L t
  have hI : zeroIdeal M v = I := by
    rw [← zeroIdeal_comap, comap_comp]
    exact eq_comap_section_of_vertical q s hs hX hY (isEffectiveCartierIdeal_zeroIdeal hr) hgen
  have hv : IsRegularSection M v := regular_of_genericPoint M v (hI ▸ hη)
  obtain ⟨e⟩ := nonempty_lineBundle_zeroIdeal_iso hr
  obtain ⟨e'⟩ := nonempty_lineBundle_zeroIdeal_iso hv
  have eqD : (⟨zeroIdeal M v, isEffectiveCartierIdeal_zeroIdeal hv⟩ : EffectiveCartierDivisor Y) =
      ⟨I, isEffectiveCartierIdeal_zeroIdeal hr⟩ := Subtype.ext hI
  rw [eqD] at e'
  exact ⟨e.symm ≪≫ e'⟩

end Langlands.AlgebraicGeometry.Picard.VerticalLineBundle
