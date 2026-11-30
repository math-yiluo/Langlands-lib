import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # Nonnegative ordinary Weyl integration with an inverse square root discriminant -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory QuotientIntegration Set
open scoped ENNReal NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] {n : ℕ}

/-- The adjoint discriminant is invariant under conjugation. -/
theorem weylDiscriminant_inv_mul_mul (x t : GeneralLinear n F) :
    weylDiscriminant (x⁻¹ * t * x) = weylDiscriminant t := by
  let e : Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
    LinearEquiv.ofLinearMap (linearAdjoint x⁻¹) (linearAdjoint x)
      (by ext a : 1; simp [linearAdjoint_apply, mul_assoc])
      (by ext a : 1; simp [linearAdjoint_apply, mul_assoc])
  have h : e.conj (linearAdjoint t - LinearMap.id) =
      linearAdjoint (x⁻¹ * t * x) - LinearMap.id := by
    rw [map_sub]
    apply LinearMap.ext
    intro a
    simp [e, linearAdjoint_apply, mul_assoc, mul_inv_rev]
  rw [weylDiscriminant, weylDiscriminant, ← h, LinearEquiv.charpoly_conj]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- Tonelli's form of the ordinary Weyl formula on a determinant window, with the
inverse square root discriminant on the group and the square root on each torus. -/
def OrdinaryWeylDiscriminantWindowLIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (S : Set (WeylTorus F n)), WeylTorus.IsRepresentativeSet S →
    ∀ (μT : ∀ T : S, Measure T.val.val)
      (ν : ∀ T : S, Measure (LeftQuotient T.val.val)),
      ∀ (hμT : ∀ T, (μT T).IsHaarMeasure)
        (hμTR : ∀ T, (μT T).IsMulRightInvariant),
      (∀ T,
        haveI := hμT T
        haveI := hμTR T
        IsCompatible T.val.val μ (μT T) (ν T)) →
      ∀ (f : GeneralLinear n F → ℝ≥0∞), Measurable f → ∀ c : ℤ,
        (∫⁻ g in degreeWindow (determinantOrder F n) n c,
            ENNReal.ofReal ((Real.sqrt
              (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹) * f g ∂μ) =
          ∑' T : S, (Nat.card T.val.RationalWeylGroup : ℝ≥0∞)⁻¹ *
            ∫⁻ t in {t : T.val.regularPoints |
                t.val.val ∈ degreeWindow (determinantOrder F n) n c},
              ENNReal.ofReal (Real.sqrt (T.val.discriminantWeight t : ℝ)) *
                (∫⁻ q, f (T.val.ordinaryOrbitMap (q, t)) ∂ν T) ∂(μT T).comap Subtype.val

private theorem coe_mul_ofReal_inv_sqrt (d : ℝ≥0) (hd : 0 < d) :
    (d : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt (d : ℝ))⁻¹) =
      ENNReal.ofReal (Real.sqrt (d : ℝ)) := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul d.coe_nonneg]
  congr 1
  calc
    (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹ =
        (Real.sqrt (d : ℝ)) ^ 2 * (Real.sqrt (d : ℝ))⁻¹ :=
      congrArg (fun a : ℝ => a * (Real.sqrt (d : ℝ))⁻¹) (Real.sq_sqrt d.coe_nonneg).symm
    _ = _ := by
      have hs := (Real.sqrt_pos.2 (show (0 : ℝ) < d from hd)).ne'
      rw [pow_two, mul_assoc, mul_inv_cancel₀ hs, mul_one]

theorem ordinaryWeylDiscriminantWindowLIntegral :
    OrdinaryWeylDiscriminantWindowLIntegralStatement.{u} := by
  classical
  intro F _ _ _ _ n _ _ μ _ S hS μT ν hμT hμTR hν f hf c
  have hreg : ∀ᵐ g ∂μ, IsRegularSemisimple g := by
    obtain rfl : ‹MeasurableSpace (GeneralLinear n F)› = borel _ := BorelSpace.measurable_eq
    exact ae_iff.mpr ((regularSemisimpleOpenConull F n).2 μ)
  let G := GeneralLinear n F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let W := degreeWindow (determinantOrder F n) n c
  let w (g : G) := ENNReal.ofReal ((Real.sqrt
    (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹)
  let fW := W.indicator (fun g => w g * f g)
  have hW : MeasurableSet W := (isOpen_degreeWindow_determinantOrder F n c).measurableSet
  have hw : Measurable w :=
    (Real.continuous_sqrt.comp
      ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
        continuous_weylDiscriminant)).measurable.inv.ennreal_ofReal
  have hfW : Measurable fW := (hw.mul hf).indicator hW
  let τ (T : S) := (μT T).comap (Subtype.val : T.val.regularPoints → T.val.val)
  let ρ (T : S) := T.val.weightedOrdinaryOrbitMeasure (ν T) (τ T) T.val.discriminantWeight
  obtain ⟨_, hsum⟩ := ordinaryWeylMeasureDecomposition F n μ S hS ρ (by
    intro T
    have := hμT T
    have := hμTR T
    exact ordinaryWeylHaarLocalPushforwards F n μ T.val (μT T) (ν T) (hν T))
  have hconull : ∀ᵐ g ∂μ, g ∈ {g : G | IsRegularSemisimple g} := hreg
  change (∫⁻ g in W, w g * f g ∂μ) = _
  rw [← lintegral_indicator hW]
  change (∫⁻ g, fW g ∂μ) = _
  rw [← Measure.restrict_eq_self_of_ae_mem hconull, hsum, lintegral_sum_measure]
  congr 1
  funext T
  have := (hν T).regular
  have := leftQuotient_locallyCompactSpace T.val.val
  have := _root_.Topology.IsOpenQuotientMap.secondCountableTopology
    (leftQuotient_isOpenQuotientMap T.val.val)
  have : SFinite (ν T) := inferInstance
  have := hμT T
  have : SFinite (τ T) := T.val.sFinite_comap_regularPoints (μT T)
  have hmap := T.val.measurable_ordinaryOrbitMap
  let WT := {t : T.val.regularPoints | t.val.val ∈ W}
  have hWT : MeasurableSet WT := hW.preimage
    (measurable_subtype_coe.comp measurable_subtype_coe)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hfW hmap]
  change _ * (∫⁻ z, fW (T.val.ordinaryOrbitMap z) ∂((ν T).prod (τ T)).withDensity
    (fun z => (T.val.discriminantWeight z.2 : ℝ≥0∞))) = _
  have hwq : Measurable (fun z : LeftQuotient T.val.val × T.val.regularPoints =>
      (T.val.discriminantWeight z.2 : ℝ≥0∞)) :=
    T.val.measurable_discriminantWeight.comp measurable_snd
  have hfq : Measurable (fun z => fW (T.val.ordinaryOrbitMap z)) := hfW.comp hmap
  rw [lintegral_withDensity_eq_lintegral_mul _ hwq hfq]
  rw [lintegral_prod_symm' _ (hwq.mul hfq), ← lintegral_indicator hWT]
  simp only [Pi.mul_apply]
  congr 1
  apply lintegral_congr
  intro t
  have horbit (q : LeftQuotient T.val.val) :
      (T.val.ordinaryOrbitMap (q, t) ∈ W ↔ t ∈ WT) ∧
        weylDiscriminant (T.val.ordinaryOrbitMap (q, t)) = weylDiscriminant t.val.val := by
    induction q using Quotient.inductionOn with
    | h x => exact ⟨inv_mul_mul_mem_degreeWindow_iff x t.val.val c,
        weylDiscriminant_inv_mul_mul x t.val.val⟩
  by_cases ht : t ∈ WT
  · rw [Set.indicator_of_mem ht]
    have hweight : 0 < T.val.discriminantWeight t :=
      T.val.discriminantWeight_pos t (T.val.weylDiscriminant_ne_zero t)
    have heq (q : LeftQuotient T.val.val) :
        (T.val.discriminantWeight t : ℝ≥0∞) * fW (T.val.ordinaryOrbitMap (q, t)) =
          ENNReal.ofReal (Real.sqrt (T.val.discriminantWeight t : ℝ)) *
            f (T.val.ordinaryOrbitMap (q, t)) := by
      dsimp only [fW, w]
      rw [Set.indicator_of_mem ((horbit q).1.mpr ht), (horbit q).2, ← mul_assoc]
      exact congrArg (· * f (T.val.ordinaryOrbitMap (q, t)))
        (coe_mul_ofReal_inv_sqrt (T.val.discriminantWeight t) hweight)
    rw [lintegral_congr heq]
    exact lintegral_const_mul _ (hf.comp (hmap.comp (measurable_id.prodMk measurable_const)))
  · rw [Set.indicator_of_notMem ht]
    have heq (q : LeftQuotient T.val.val) :
        (T.val.discriminantWeight t : ℝ≥0∞) * fW (T.val.ordinaryOrbitMap (q, t)) = 0 := by
      dsimp only [fW]
      rw [Set.indicator_of_notMem (fun h => ht ((horbit q).1.mp h)), mul_zero]
    rw [lintegral_congr heq, lintegral_zero]

end Langlands.BaseChange
