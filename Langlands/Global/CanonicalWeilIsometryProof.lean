import Langlands.Global.CanonicalWeilIsometryStatement
import Langlands.Analysis.NormalizedL2Pullback

/-! # Normalized transport through the canonical adelic quotients -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme

namespace Langlands.Global.AdelicWeilRestriction
open AdelicGroupPoints RestrictionSplitCentre

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {W : GroupScheme (Spec (CommRingCat.of F))} [IsAffine W.X.left] [LocallyOfFiniteType W.X.hom]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The adelic point comparison identifies the two subgroups defining
the canonical quotients, including their positive central factors. -/
theorem map_canonicalRationalSubgroup (hW : IsConnectedReductive W) (hG : IsConnectedReductive G)
    (w : W ≅ AffineWeil.groupScheme F K G) :
    (canonicalRationalSubgroup F W).map (ambientEquiv F K w).toMonoidHom =
      canonicalRationalSubgroup K G := by
  let := canonical_finiteIndex F W hW
  let := canonical_finiteIndex K G hG
  have hF := isSplitComponent_canonicalComponent F W
  have hK := isSplitComponent_canonicalComponent K G
  obtain ⟨I, _, ⟨e⟩⟩ := hF.1.1.1
  obtain ⟨J, _, ⟨e'⟩⟩ := hK.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let : Fintype J := Fintype.ofFinite J
  have he := map_imageSubgroup_eq F K w
    (canonical_characterRestrict_injective F W centralSplitTorusCharacter hW) e
    (canonical_characterRestrict_injective K G centralSplitTorusCharacter hG) e' hF.1.2 hK
  change (canonicalSubgroup F W ⊔ AdelicGroupPoints.rationalSubgroup F W).map _ =
    canonicalSubgroup K G ⊔ AdelicGroupPoints.rationalSubgroup K G
  rw [Subgroup.map_sup, canonicalSubgroup_eq_imageSubgroup, he,
    canonicalSubgroup_eq_imageSubgroup, map_rationalSubgroup_eq]

theorem canonicalWeilIsometry : CanonicalWeilIsometryStatement := by
  intro F K _ _ _ _ _ W _ _ G _ _ hW hG w
  let e := ambientEquiv F K w
  have he (x) : e x ∈ canonicalRationalSubgroup K G ↔ x ∈ canonicalRationalSubgroup F W := by
    rw [← map_canonicalRationalSubgroup hW hG w]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact e.injective heq ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  let q := LeftCosetSpace.measurableEquivOfMulEquiv e
    (canonicalRationalSubgroup F W) (canonicalRationalSubgroup K G) he
  have hright (g) (z : CanonicalQuotient F W) :
      q (LeftCosetSpace.rightTranslate (canonicalRationalSubgroup F W) g z) =
        LeftCosetSpace.rightTranslate (canonicalRationalSubgroup K G) (e g) (q z) := by
    induction z using Quotient.inductionOn with
    | _ x =>
      change LeftCosetSpace.mk (canonicalRationalSubgroup K G) (e (x * g)) =
        LeftCosetSpace.mk (canonicalRationalSubgroup K G) (e x * e g)
      rw [map_mul]
  let c := normOneHaarFactor F K w
  have hc : c ≠ 0 := (normOneHaarFactor_pos F K w).ne'
  have hm : (canonicalMeasure F W).map q = (c : ℝ≥0∞) • canonicalMeasure K G := by
    let a := normOneToQuotient F W (canonicalRestrictionTorus F W)
      (canonicalRestrictionComponent F W)
    let b := normOneToQuotient K G (canonicalRestrictionTorus K G)
      (canonicalRestrictionComponent K G)
    have ha : Measurable a := measurable_normOneToQuotient _ _ _ _
    have hb : Measurable b := measurable_normOneToQuotient _ _ _ _
    have hq : q ∘ a = b ∘ normOneQuotientEquiv F K w := by
      funext z
      induction z using Quotient.inductionOn with
      | _ x => rfl
    change Measure.map q (Measure.map a (normOneRationalQuotientHaarMeasure F W)) =
      (c : ℝ≥0∞) • Measure.map b (normOneRationalQuotientHaarMeasure K G)
    rw [Measure.map_map q.measurable ha, hq, ← Measure.map_map hb
      (normOneQuotientEquiv F K w).measurable, map_normOneQuotientHaar,
      Measure.map_smul (c : ℝ≥0∞) hb.aemeasurable]
  let U := NormalizedL2Pullback.isometryEquiv q c hc hm
  let invW := canonicalMeasure_rightInvariant F W centralSplitTorusCharacter hW
  let invG := canonicalMeasure_rightInvariant K G centralSplitTorusCharacter hG
  refine ⟨U.symm, ?_⟩
  intro g y
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  generalize hf : U.symm y = f
  have hy : y = U f := by rw [← hf, LinearIsometryEquiv.apply_symm_apply]
  rw [hy]
  change U (rationalQuotientL2RightTranslate K G _ invG (e g) f) =
    rationalQuotientL2RightTranslate F W _ invW g (U f)
  apply Lp.ext
  filter_upwards [NormalizedL2Pullback.coeFn_isometryEquiv q c hc hm
      (rationalQuotientL2RightTranslate K G _ invG (e g) f),
    QuasiMeasurePreserving.ae_eq_comp (NormalizedL2Pullback.quasiMeasurePreserving q c hm)
      (coeFn_rationalQuotientL2RightTranslate K G _ invG (e g) f),
    coeFn_rationalQuotientL2RightTranslate F W _ invW g (U f),
    QuasiMeasurePreserving.ae_eq_comp (invW g).quasiMeasurePreserving
      (NormalizedL2Pullback.coeFn_isometryEquiv q c hc hm f)] with z h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 2
  exact (hright g z).symm

end Langlands.Global.AdelicWeilRestriction
