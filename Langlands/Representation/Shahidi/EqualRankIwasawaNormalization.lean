import Langlands.Representation.Shahidi.UnipotentProduct
import Langlands.Representation.RankinSelberg.RecursiveQuotientIntegrationProof

/-! # The equal-rank Iwasawa measure

The order of the column, smaller group and center in Shahidi (1984), p. 76,
introduces the inverse determinant in the additive column measure. -/

noncomputable section

open MeasureTheory Measure
open scoped NNReal ENNReal

namespace Langlands.Shahidi

open GeneralLinear RankinSelberg RankinSelberg.RecursiveIntegration RankinSelberg.LastRowReduction

universe uF

private theorem lastColumnUnipotent_eq_col {F : Type uF} [Field F] {r : ℕ}
    (v : Fin (r + 1) → F) : lastColumnUnipotent (r + 1) v = col v := by
  apply Units.ext
  rfl

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [T2Space F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]
variable {r : ℕ}

local notation "𝒪[" F "]" => Valuation.integer (ValuativeRel.valuation F)

private instance matrix_locallyCompact (m : ℕ) :
    LocallyCompactSpace (Matrix (Fin m) (Fin m) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin m → F))

private instance gl_secondCountable (m : ℕ) : SecondCountableTopology (GeneralLinear m F) := by
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) F) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → F))
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

private instance units_secondCountable : SecondCountableTopology Fˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

private instance units_locallyCompact : LocallyCompactSpace Fˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).locallyCompactSpace

section Iwasawa

local notation "𝒦[" F ", " n "]" => GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]
  [MeasurableSpace (GeneralLinear (r + 1) F)] [BorelSpace (GeneralLinear (r + 1) F)]
  [MeasurableSpace (GeneralLinear (r + 2) F)] [BorelSpace (GeneralLinear (r + 2) F)]
  [MeasurableSpace 𝒦[F, r + 2]] [BorelSpace 𝒦[F, r + 2]]

set_option maxHeartbeats 1000000 in
/-- In Shahidi's order `u(x) diag(a,1) z k`, the normalized Haar measure is
the pushforward of the column, smaller-group, center and compact measures
weighted by the inverse of `|det a|`. -/
theorem generalLinearHaar_eq_iwasawaMeasureFromFactors (χ : F →*₀ ℝ≥0)
    (abv : AbsoluteValue F ℝ) (hχ : ∀ x, abv x = χ x)
    (habv : Continuous (fun x : F => abv x))
    (hdet : ∀ M : Matrix (Fin (r + 1)) (Fin (r + 1)) F, M.det ≠ 0 →
      (columnHaar F r).map (Matrix.toLin' M) = (χ M.det)⁻¹ • columnHaar F r)
    (dk : Measure 𝒦[F, r + 2]) [SigmaFinite dk]
    (hdk : dk.map (Subtype.val : 𝒦[F, r + 2] → GeneralLinear (r + 2) F) =
      (generalLinearHaar F (r + 1)).restrict (𝒦[F, r + 2] : Set (GeneralLinear (r + 2) F))) :
    generalLinearHaar F (r + 1) =
      iwasawaMeasureFromFactors 𝒪[F] (r + 1) abv (columnHaar F r) (generalLinearHaar F r)
        (localMultiplicativeHaar F) dk := by
  let G := GeneralLinear (r + 2) F
  let A := GeneralLinear (r + 1) F
  let U := Fin (r + 1) → F
  let K := 𝒦[F, r + 2]
  let ρ := (localMultiplicativeHaar F).prod ((generalLinearHaar F r).prod (columnHaar F r))
  let η := ((columnHaar F r).prod (generalLinearHaar F r)).prod (localMultiplicativeHaar F)
  let w : A → ℝ≥0∞ := fun a => ENNReal.ofReal ((abv a.val.det)⁻¹)
  have hw' : Continuous (fun a : A => (abv a.val.det)⁻¹) :=
    (habv.comp (Continuous.matrix_det Units.continuous_val)).inv₀
      (fun a => abv.ne_zero_iff.mpr (Matrix.isUnits_det_units a).ne_zero)
  have hw : Measurable w := (ENNReal.continuous_ofReal.comp hw').measurable
  have hK_eq : K = Conductor.integralSubgroup 𝒪[F] (r + 1) := by
    ext g
    simp only [K, GeneralLinearGroup.mem_integralSubgroup, Conductor.mem_integralSubgroup]
  have hK : MeasurableSet (K : Set G) :=
    (GeneralLinearGroup.isOpen_integralSubgroup (Fin (r + 2)) 𝒪[F]
      (HarmonicAnalysis.GeneralLocalField.isOpen_integer F)).measurableSet
  suffices hIntegral : ∀ Φ : G → ℝ≥0∞, Measurable Φ →
      (∫⁻ y, Φ y ∂iwasawaMeasureFromFactors 𝒪[F] (r + 1) abv (columnHaar F r)
          (generalLinearHaar F r) (localMultiplicativeHaar F) dk) =
        ∫⁻ y, Φ y ∂generalLinearHaar F (r + 1) by
    ext S hS
    simpa only [lintegral_indicator_one hS] using
      (hIntegral (S.indicator 1) (measurable_const.indicator hS)).symm
  intro Φ hΦ
  have hΦI (k : K) :
      Measurable (fun p : (U × A) × Fˣ => Φ (iwasawaMeasureMap 𝒪[F] (r + 1) (p, k))) :=
    hΦ.comp ((continuous_iwasawaMeasureMap 𝒪[F] (r + 1)).comp
      (continuous_id.prodMk continuous_const)).measurable
  have hΦP (k : G) : Measurable (fun p : Fˣ × (A × U) => Φ (parabolicPoint p * k)) :=
    hΦ.comp (continuous_parabolicPoint.mul continuous_const).measurable
  have hi (k : K) :
      (∫⁻ p, w p.1.2 * Φ (iwasawaMeasureMap 𝒪[F] (r + 1) (p, k)) ∂η) =
        ∫⁻ p, Φ (parabolicPoint p * (k : G)) ∂ρ := by
    have hη : Measurable (fun p : (U × A) × Fˣ =>
        w p.1.2 * Φ (iwasawaMeasureMap 𝒪[F] (r + 1) (p, k))) :=
      (hw.comp measurable_fst.snd).mul (hΦI k)
    rw [show η = _ from rfl, lintegral_prod_symm _ hη.aemeasurable,
      show ρ = _ from rfl, lintegral_prod _ (hΦP (k : G)).aemeasurable]
    refine lintegral_congr fun z => ?_
    have hηz : Measurable (fun x : U × A =>
        w x.2 * Φ (iwasawaMeasureMap 𝒪[F] (r + 1) ((x, z), k))) :=
      hη.comp measurable_prodMk_right
    have hρz : Measurable (fun y : A × U => Φ (parabolicPoint (z, y) * (k : G))) :=
      (hΦP (k : G)).comp measurable_prodMk_left
    rw [lintegral_prod_symm _ hηz.aemeasurable, lintegral_prod _ hρz.aemeasurable]
    refine lintegral_congr fun a => ?_
    let Φ' : G → ℝ≥0∞ := fun g => Φ (g * GeneralLinear.scalar z * (k : G))
    have hΦ' : Measurable Φ' :=
      hΦ.comp ((continuous_id.mul continuous_const).mul continuous_const).measurable
    change (∫⁻ v, w a * Φ' (lastColumnUnipotent (r + 1) v * rankInclusion 1 a)
      ∂columnHaar F r) = ∫⁻ v, Φ' (rankInclusion 1 a * col v) ∂columnHaar F r
    simp_rw [lastColumnUnipotent_eq_col]
    have hΦc : Measurable (fun v : U => Φ' (col v * rankInclusion 1 a)) :=
      hΦ'.comp (continuous_col.mul continuous_const).measurable
    rw [lintegral_const_mul _ hΦc]
    have hwa : w a = (χ a.val.det : ℝ≥0∞)⁻¹ := by
      dsimp [w]
      rw [hχ, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv]
      exact (map_ne_zero χ).mpr (Matrix.isUnits_det_units a).ne_zero
    rw [hwa]
    exact lintegral_col_mul_rankInclusion χ _ hdet a Φ' hΦ'
  have hP : Measurable (fun p : (Fˣ × (A × U)) × G => Φ (parabolicPoint p.1 * p.2)) :=
    hΦ.comp ((continuous_parabolicPoint.comp continuous_fst).mul continuous_snd).measurable
  have hInt : Measurable (fun k : G => ∫⁻ p, Φ (parabolicPoint p * k) ∂ρ) :=
    hP.lintegral_prod_left
  calc
    (∫⁻ y, Φ y ∂iwasawaMeasureFromFactors 𝒪[F] (r + 1) abv (columnHaar F r)
        (generalLinearHaar F r) (localMultiplicativeHaar F) dk) =
        ∫⁻ k, ∫⁻ p, w p.1.2 * Φ (iwasawaMeasureMap 𝒪[F] (r + 1) (p, k)) ∂η ∂dk := by
      unfold iwasawaMeasureFromFactors iwasawaCoordinateMeasure
      rw [lintegral_map hΦ (continuous_iwasawaMeasureMap 𝒪[F] (r + 1)).measurable]
      change (∫⁻ p, Φ (iwasawaMeasureMap 𝒪[F] (r + 1) p)
        ∂(η.prod dk).withDensity (fun p => w p.1.1.2)) = _
      have hwt : Measurable (fun p : (((U × A) × Fˣ) × K) => w p.1.1.2) :=
        hw.comp measurable_fst.fst.snd
      have hFt : Measurable (fun p : (((U × A) × Fˣ) × K) =>
          Φ (iwasawaMeasureMap 𝒪[F] (r + 1) p)) :=
        hΦ.comp (continuous_iwasawaMeasureMap 𝒪[F] (r + 1)).measurable
      rw [lintegral_withDensity_eq_lintegral_mul _ hwt hFt]
      exact lintegral_prod_symm _ (hwt.mul hFt).aemeasurable
    _ = ∫⁻ k, ∫⁻ p, Φ (parabolicPoint p * (k : G)) ∂ρ ∂dk :=
      lintegral_congr hi
    _ = ∫⁻ k in (K : Set G), ∫⁻ p, Φ (parabolicPoint p * k) ∂ρ
        ∂generalLinearHaar F (r + 1) := by
      rw [← lintegral_map hInt continuous_subtype_val.measurable, hdk]
    _ = ∫⁻ y, Φ y ∂generalLinearHaar F (r + 1) := by
      have hfac (y : G) : ∃ p, ∃ k ∈ K, y = parabolicPoint (n := r) p * k := by
        simpa only [hK_eq] using exists_parabolicPoint_mul (n := r) (ValuativeRel.valuation F) y
      rw [CompactFactorization.lintegral_restrict_lintegral_mul (generalLinearHaar F (r + 1))
        K hK ρ parabolicPoint continuous_parabolicPoint.measurable hfac
        (fun p => ⟨parabolicShift p, measurePreserving_parabolicShift _ _ _ p,
          parabolicPoint_shift p⟩) Φ hΦ, hK_eq, show ρ = _ from rfl,
        measure_parabolicPoint_preimage, one_mul]

end Iwasawa

section Unipotent

private theorem upperLeftUnipotent_val_eq_rankInclusion {E : Type uF} [Field E] {n : ℕ}
    (u : upperUnipotent n E) :
    (upperLeftUnipotent u).val = (rankInclusion 1) u.val := by
  apply Units.ext
  ext i j
  have hl : Fin.last n = (0 : Fin 1).natAdd n := by ext; simp
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [upperLeftUnipotent_corner]
    rw [hl]
    change 1 = blockSum (u.val, (1 : GeneralLinear 1 E)) ((0 : Fin 1).natAdd n)
      ((0 : Fin 1).natAdd n)
    simp
  · rw [upperLeftUnipotent_bottom]
    rw [hl]
    exact (blockSum_apply_right_left u.val (1 : GeneralLinear 1 E) 0 _).symm
  · rw [upperLeftUnipotent_column]
    rw [hl]
    exact (blockSum_apply_left_right u.val (1 : GeneralLinear 1 E) _ 0).symm
  · exact (upperLeftUnipotent_left u _ _).trans
      (blockSum_apply_left u.val (1 : GeneralLinear 1 E) _ _).symm

variable [MeasurableSpace (upperUnipotent (r + 1) F)] [BorelSpace (upperUnipotent (r + 1) F)]
  [MeasurableSpace (upperUnipotent (r + 2) F)] [BorelSpace (upperUnipotent (r + 2) F)]

/-- In the order of item 1, normalized unipotent Haar measure is the product
of the smaller unipotent measure and the normalized column measure. -/
theorem unipotentHaar_eq_unipotentProductMeasure (χ : F →*₀ ℝ≥0)
    (hdet : ∀ M : Matrix (Fin (r + 1)) (Fin (r + 1)) F, M.det ≠ 0 →
      (columnHaar F r).map (Matrix.toLin' M) = (χ M.det)⁻¹ • columnHaar F r) :
    unipotentHaar F (r + 1) =
      unipotentProductMeasure (unipotentHaar F r) (columnHaar F r) := by
  let N := upperUnipotent (r + 1) F
  let X := Fin (r + 1) → F
  let dN := unipotentHaar F r
  let dX := columnHaar F r
  let : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace N := GeneralLinear.UpperUnipotent.locallyCompactSpace
  have hchange : Measurable (Function.uncurry (fun u : N => fun x : X => u.val.val.mulVec x)) :=
    ((Units.continuous_val.comp continuous_subtype_val |>.comp continuous_fst).matrix_mulVec
      continuous_snd).measurable
  have hpres : MeasurePreserving
      (fun p : N × X => (p.1, p.1.val.val.mulVec p.2)) (dN.prod dX) (dN.prod dX) := by
    refine (MeasurePreserving.id dN).skew_product hchange (Filter.Eventually.of_forall fun u => ?_)
    change (dX.map (Matrix.toLin' u.val.val)) = dX
    rw [hdet _ (Matrix.isUnits_det_units u.val).ne_zero, unipotent_det u, map_one, inv_one,
      one_smul]
  have hprod :
      (unipotentProduct (F := F) (n := r + 1)) =
        fun p : N × X => unipotentCoordinates (p.1.val.val.mulVec p.2, p.1) := by
    funext p
    apply Subtype.ext
    change (upperLeftUnipotent p.1).val * lastColumnUnipotent (r + 1) p.2 =
      col (p.1.val.val.mulVec p.2) * rankInclusion 1 p.1.val
    rw [upperLeftUnipotent_val_eq_rankInclusion, lastColumnUnipotent_eq_col, rankInclusion_mul_col]
  have he := (Measure.measurePreserving_swap (μ := dN) (ν := dX)).comp hpres
  symm
  rw [unipotentProductMeasure, hprod]
  change Measure.map (unipotentCoordinates ∘
    (Prod.swap ∘ (fun p : N × X => (p.1, p.1.val.val.mulVec p.2)))) (dN.prod dX) = _
  rw [← Measure.map_map measurable_unipotentCoordinates he.measurable, he.map_eq]
  exact coordinateMeasure_columnHaar χ hdet

end Unipotent

end Langlands.Shahidi
