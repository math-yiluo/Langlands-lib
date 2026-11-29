import Langlands.Automorphic.GroupSchemePositiveQuotientCuspidalOperatorComparisonStatement

/-! # The positive-factor average preserves the full cuspidal operator -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme

/-- Change to the normalized positive and norm-one coordinates and use that each
right translation on the positive rational quotient depends only on its norm-one factor. -/
theorem groupSchemePositiveQuotientCuspidalOperatorComparison :
    GroupSchemePositiveQuotientCuspidalOperatorComparisonStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _ f hf
  let μA := normalizedPositiveHaarMeasure F G T i hi I e hc
  let := normalizedPositiveHaarMeasure_sigmaFinite F G T i hi I e hc
  let μN : Measure (normOneSubgroup F G) := Measure.haar
  let μG : Measure (AdelicGroupPoints F G) := Measure.haar
  let d := normOneDecomposition F G T i hi I e
  let p := normOneProjection F G T i hi I e hc
  let ρ := fullAEL2CuspidalRightAction F G hPD hG T i hi I e hc
  let fOne (n : normOneSubgroup F G) := ∫ a, f (d (a, n)) ∂μA
  have hd : MeasurePreserving d (μA.prod μN) μG :=
    measurePreserving_normOneDecomposition F G T i hi I e hc
  have hfprod : Integrable (fun x => f (d x)) (μA.prod μN) :=
    (hd.integrable_comp_emb d.toMeasurableEquiv.measurableEmbedding).2 hf
  refine ⟨hfprod.integral_prod_right, ?_⟩
  let Γ := positiveRationalSubgroup F G T i
  let j := positiveQuotientHomeomorph F G T i hi I e hc
  have hTranslate (g : AdelicGroupPoints F G) (q : PositiveRationalQuotient F G T i) :
      LeftCosetSpace.rightTranslate Γ g q =
        LeftCosetSpace.rightTranslate Γ (p g : AdelicGroupPoints F G) q := by
    obtain ⟨q, rfl⟩ := j.surjective q
    rw [← positiveQuotientHomeomorph_rightTranslate F G T i hi I e hc g,
      ← positiveQuotientHomeomorph_rightTranslate F G T i hi I e hc
        (p g : AdelicGroupPoints F G), normOneProjection_normOne]
  have hAction (g : AdelicGroupPoints F G)
      (v : fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc) :
      ρ g v = ρ (p g : AdelicGroupPoints F G) v := by
    apply Subtype.ext
    let μQ := positiveRationalQuotientHaarMeasure F G T i
    let hInv := haarQuotientMeasureRightInvariant F G T i hi I e hc
    change quotientL2RightTranslate F G T i μQ hInv g v.val =
      quotientL2RightTranslate F G T i μQ hInv (p g) v.val
    apply Lp.ext
    filter_upwards [coeFn_quotientL2RightTranslate F G T i μQ hInv g v.val,
      coeFn_quotientL2RightTranslate F G T i μQ hInv (p g) v.val] with q hg hp
    rw [hg, hp, hTranslate]
  have hp (a : intrinsicSubgroup F T) (n : normOneSubgroup F G) : p (d (a, n)) = n := by
    change normOneProjection F G T i hi I e hc (positivePointMap F G T i a * n) = n
    rw [map_mul, normOneProjection_positivePointMap, normOneProjection_normOne, one_mul]
  apply ContinuousLinearMap.ext
  intro v
  let k (g : AdelicGroupPoints F G) := f g • ρ g v
  have hk : Integrable k μG :=
    fullAEL2CuspidalActionIntegrand_integrable F G hPD hG T i hi I e hc μG f hf v
  have hkprod : Integrable (fun x => k (d x)) (μA.prod μN) :=
    (hd.integrable_comp_emb d.toMeasurableEquiv.measurableEmbedding).2 hk
  change (∫ g, k g ∂μG) = ∫ n : normOneSubgroup F G, fOne n • ρ n v ∂μN
  calc
    (∫ g, k g ∂μG) = ∫ x, k (d x) ∂(μA.prod μN) :=
      (hd.integral_comp' (f := d.toMeasurableEquiv) k).symm
    _ = ∫ n, ∫ a, k (d (a, n)) ∂μA ∂μN := integral_prod_symm _ hkprod
    _ = ∫ n : normOneSubgroup F G, fOne n • ρ n v ∂μN := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun n => by
        calc
          (∫ a, k (d (a, n)) ∂μA) = ∫ a, f (d (a, n)) • ρ n v ∂μA := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun a => by
              change f (d (a, n)) • ρ (d (a, n)) v = f (d (a, n)) • ρ n v
              rw [hAction, hp]
          _ = fOne n • ρ n v := integral_smul_const _ _

end Langlands.Automorphic.GroupSchemeFunctions
