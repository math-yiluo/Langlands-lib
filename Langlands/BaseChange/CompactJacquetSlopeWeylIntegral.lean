import Langlands.BaseChange.CompactJacquetSlopeTori
import Langlands.BaseChange.CompactJacquetSlopeWeylMeasure
import Langlands.BaseChange.OrdinaryWeylIntegralDecomposition

/-! # The Weyl integral on an ordered slope saturation -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Jacquet MeasureTheory QuotientIntegration Set _root_.Topology
open scoped ENNReal NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

namespace WeylTorus

/-- In regular torus coordinates the chamber pushforward uses the
restriction to the product with the open torus chamber. -/
theorem map_restrict_ordinaryOrbitMap_compactJacquetSlopePoints
    (T : WeylTorus F n) (B : BlockShape n) (hT : T.val ≤ B.leviSubgroup F)
    {μ ρT} (h : T.HasOrdinaryLocalPushforwards μ ρT) :
    (ρT.restrict (univ ×ˢ T.compactJacquetSlopePoints B hT)).map T.ordinaryOrbitMap =
      (Nat.card (T.LeviRationalWeylGroup B) : ℝ≥0∞) •
        μ.restrict (range (T.compactJacquetSlopeOrbitMap B hT)) := by
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : SecondCountableTopology (LeftQuotient T.val) :=
    (leftQuotient_isOpenQuotientMap T.val).secondCountableTopology
  let : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology T.regularPoints := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (T.compactJacquetSlopePoints B hT) :=
    IsInducing.subtypeVal.secondCountableTopology
  let j : LeftQuotient T.val × T.compactJacquetSlopePoints B hT →
      LeftQuotient T.val × T.regularPoints := Prod.map id Subtype.val
  have hj : MeasurableEmbedding j := (IsOpenEmbedding.id.prodMap
    (T.isOpen_compactJacquetSlopePoints B hT).isOpenEmbedding_subtypeVal).measurableEmbedding
  have hrange : range j = univ ×ˢ T.compactJacquetSlopePoints B hT := by
    simp only [j, range_prodMap, range_id, Subtype.range_coe]
  rw [← hrange, ← hj.map_comap, Measure.map_map
    T.continuous_ordinaryOrbitMap.measurable hj.measurable]
  exact T.map_compactJacquetSlopeOrbitMap B hT h

/-- The torus integrand on the chamber uses the reciprocal Levi Weyl order. -/
def compactJacquetSlopeOrbitIntegrand (T : WeylTorus F n) (B : BlockShape n)
    (ν : Measure (LeftQuotient T.val)) (w : T.regularPoints → ℝ≥0)
    (f : GeneralLinear n F → ℂ) (t : T.regularPoints) : ℂ :=
  ((Nat.card (T.LeviRationalWeylGroup B) : ℝ≥0∞)⁻¹).toReal •
    ((w t : ℝ) • ∫ q, f (T.ordinaryOrbitMap (q, t)) ∂ν)

end WeylTorus

/-- Integration on a regular slope saturation is a sum of the weighted
Weyl quotient integrals over the open torus chambers. -/
def CompactJacquetSlopeWeylIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (B : BlockShape n) (μ : Measure (GeneralLinear n F))
    (S : Set (CompactJacquetSlopeTorus F B)),
    CompactJacquetSlopeTorus.IsRepresentativeSet S →
    ∀ (ν : ∀ T : S, Measure (LeftQuotient T.val.val.val))
      (τ : ∀ T : S, Measure T.val.val.regularPoints)
      (w : ∀ T : S, T.val.val.regularPoints → ℝ≥0),
      (∀ T : S, SFinite (ν T)) → (∀ T : S, SFinite (τ T)) →
      (∀ T : S, Measurable (w T)) → (∀ T : S, ∀ᵐ t ∂τ T, 0 < w T t) →
      (∀ T : S, T.val.val.HasOrdinaryLocalPushforwards μ
        (T.val.val.weightedOrdinaryOrbitMeasure (ν T) (τ T) (w T))) →
      ∀ f : GeneralLinear n F → ℂ, IntegrableOn f (compactJacquetSlopeSaturation B) μ →
        let C (T : S) := T.val.val.compactJacquetSlopePoints B T.val.le_levi
        let J (T : S) := T.val.val.compactJacquetSlopeOrbitIntegrand B (ν T) (w T) f
        (∀ T : S, ∀ᵐ t ∂(τ T).restrict (C T),
          Integrable (fun q => f (T.val.val.ordinaryOrbitMap (q, t))) (ν T)) ∧
        (∀ T : S, IntegrableOn (J T) (C T) (τ T)) ∧
        Summable (fun T : S => ∫ t in C T, ‖J T t‖ ∂τ T) ∧
        (∫ g in compactJacquetSlopeSaturation B, f g ∂μ) =
          ∑' T : S, ∫ t in C T, J T t ∂τ T

theorem compactJacquetSlopeWeylIntegral : CompactJacquetSlopeWeylIntegralStatement.{u} := by
  intro F _ _ _ _ n _ _ B μ S hS ν τ w hν hτ hw hpos hlocal f hf
  obtain ⟨hc, hopen, hd, hcover⟩ := (compactJacquetSlopeTori F n B).2 S hS
  let : Countable S := hc
  let C (T : S) := T.val.val.compactJacquetSlopePoints B T.val.le_levi
  let ρ (T : S) := T.val.val.weightedOrdinaryOrbitMeasure (ν T) ((τ T).restrict (C T)) (w T)
  let c (T : S) := (Nat.card (T.val.val.LeviRationalWeylGroup B) : ℝ≥0∞)
  let p (T : S) := T.val.val.ordinaryOrbitMap
  let μpart (T : S) := μ.restrict T.val.orbitRange
  have hmap (T : S) : (ρ T).map (p T) = c T • μpart T := by
    have := hτ T
    have hC : MeasurableSet (C T) :=
      (T.val.val.isOpen_compactJacquetSlopePoints B T.val.le_levi).measurableSet
    have hr : ρ T = (T.val.val.weightedOrdinaryOrbitMeasure (ν T) (τ T) (w T)).restrict
        (univ ×ˢ C T) := by
      simp only [ρ, WeylTorus.weightedOrdinaryOrbitMeasure,
        restrict_withDensity (MeasurableSet.univ.prod hC),
        ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hr]
    exact T.val.val.map_restrict_ordinaryOrbitMap_compactJacquetSlopePoints B T.val.le_levi
      (hlocal T)
  have hsum : μ.restrict (compactJacquetSlopeSaturation B) = Measure.sum μpart := by
    rw [← hcover, Measure.restrict_iUnion hd (fun T => (hopen T).1.measurableSet)]
  have hfSum : Integrable f (Measure.sum μpart) := hsum ▸ hf
  have hfMap (T : S) : Integrable f ((ρ T).map (p T)) := by
    rw [hmap]
    exact (hf.mono_set T.val.orbitRange_subset_saturation).smul_measure (by simp [c])
  have hp (T : S) : Measurable (p T) := by
    let : SecondCountableTopology (GeneralLinear n F) :=
      LocalFieldTopology.generalLinear_secondCountableTopology F n
    let : SecondCountableTopology (LeftQuotient T.val.val.val) :=
      (leftQuotient_isOpenQuotientMap T.val.val.val).secondCountableTopology
    let : SecondCountableTopology T.val.val.val := IsInducing.subtypeVal.secondCountableTopology
    let : SecondCountableTopology T.val.val.regularPoints :=
      IsInducing.subtypeVal.secondCountableTopology
    exact T.val.val.continuous_ordinaryOrbitMap.measurable
  let H (T : S) (t : T.val.val.regularPoints) :=
    (w T t : ℝ) • ∫ q, f (p T (q, t)) ∂ν T
  have hFubini (T : S) :
      (∀ᵐ t ∂(τ T).restrict (C T), Integrable (fun q => f (p T (q, t))) (ν T)) ∧
        IntegrableOn (H T) (C T) (τ T) ∧
        (∫ z, f (p T z) ∂ρ T) = ∫ t in C T, H T t ∂τ T ∧
        (∫ t in C T, ‖H T t‖ ∂τ T) ≤ ∫ z, ‖f (p T z)‖ ∂ρ T := by
    have := hν T
    have := hτ T
    exact Analysis.integral_prod_withDensity_snd (hw T) (ae_restrict_le (hpos T))
      ((hfMap T).comp_measurable (hp T))
  let J (T : S) := T.val.val.compactJacquetSlopeOrbitIntegrand B (ν T) (w T) f
  have hJInt (T : S) : IntegrableOn (J T) (C T) (τ T) :=
    (hFubini T).2.1.smul (c T)⁻¹.toReal
  have hcancel (T : S) : (c T)⁻¹.toReal * (c T).toReal = 1 := by
    have hcne : c T ≠ 0 := by
      dsimp only [c]
      exact_mod_cast (T.val.val.natCard_leviRationalWeylGroup_pos B).ne'
    rw [← ENNReal.toReal_mul, ENNReal.inv_mul_cancel hcne (by simp [c]), ENNReal.toReal_one]
  have hJBound (T : S) : (∫ t in C T, ‖J T t‖ ∂τ T) ≤ ∫ g, ‖f g‖ ∂μpart T := by
    have heq (t : T.val.val.regularPoints) :
        ‖J T t‖ = (c T)⁻¹.toReal • ‖H T t‖ := by
      change ‖(c T)⁻¹.toReal • H T t‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
    calc
      _ = (c T)⁻¹.toReal • (∫ t in C T, ‖H T t‖ ∂τ T) := by simp_rw [heq, integral_smul]
      _ ≤ (c T)⁻¹.toReal • ∫ z, ‖f (p T z)‖ ∂ρ T :=
        mul_le_mul_of_nonneg_left (hFubini T).2.2.2 ENNReal.toReal_nonneg
      _ = ∫ g, ‖f g‖ ∂μpart T := by
        rw [← integral_map (hp T).aemeasurable (hfMap T).norm.aestronglyMeasurable,
          hmap, integral_smul_measure, smul_smul, hcancel, one_smul]
  refine ⟨fun T => (hFubini T).1, hJInt, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hJBound hfSum.summable_integral
  · rw [hsum, integral_sum_measure hfSum]
    apply tsum_congr
    intro T
    symm
    change (∫ t in C T, (c T)⁻¹.toReal • H T t ∂τ T) = ∫ g, f g ∂μpart T
    rw [integral_smul, ← (hFubini T).2.2.1,
      ← integral_map (hp T).aemeasurable (hfMap T).aestronglyMeasurable, hmap,
      integral_smul_measure, smul_smul, hcancel, one_smul]

end Langlands.BaseChange
