import Langlands.Representation.RealReductive.CartanNegativeWeylStabilizer
import Langlands.Representation.RealReductive.CartanWeylDiscriminant

/-! # Integration of a Weyl expansion on the imaginary Cartan cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ENNReal

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ Φ₀ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (H : Set R.zeroGroup)
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Once a Cartan character term has an imaginary Weyl expansion at the
prescribed character, integration of its conjugates gives a nonzero
multiple of the Fourier coefficient of the invariant integral. The multiple
is fixed by the expansion, the finite sets and the Haar normalizations. -/
theorem exists_integral_cartanCharacterSum_eq_fourierCoefficient
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    [IsMulRightInvariant μH] (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μH ν)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} {ηI : R.rhoCover 𝔥 ΦI →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η) (hUnit : ∀ x, ‖(η x : ℂ)‖ = 1)
    (hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI)
    (T : H → ℂ) (S : Finset N) (hS : S.Nonempty)
    {ι : Type w} (s : Finset ι) (hs : s.Nonempty) (a : ι → N) (c : ℂ) (hc : c ≠ 0)
    (hExpansion :
      let hInner := connectedRealPointsInnerType 𝔸 G R hR
      ∀ x : R.rhoCover 𝔥 ΦI, R.IsRegular (x.val.1 : G) →
        R.weylDenominator 𝔥 ΦI x * T x.val.1 =
          (‖R.weylDenominator 𝔥 ΦI x‖ : ℂ) *
            (c * ∑ i ∈ s, R.imaginarySignature 𝔥 ΦI
              ((ΦI).image (R.normalizerTransport hInner h𝔥 (a i))) *
                (↑((ηI (imaginaryRhoCoverWeylHom hInner h𝔥 (a i) hΦ x))⁻¹) : ℂ))) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
    ∃ b : ℂ, b ≠ 0 ∧
      ∀ (f : R.zeroGroup → ℂ) (F : R.rhoCover 𝔥 Φ → ℂ),
        Continuous F → Integrable F μCover →
        (∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x) →
        (∫ h : H, (Real.sqrt |R.weylDiscriminant (h : G)| : ℂ) *
            cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f *
            (∑ n ∈ S, T (R.cartanConj 𝔥 n h)) ∂μH) =
          b * ∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover := by
  intro μCover _
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  let μBase := Measure.map (R.rhoCoverProjection 𝔥 Φ) μCover
  let : μBase.IsHaarMeasure := isHaarMeasure_map_rhoCoverProjection Φ μCover
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let scale := haarScalarFactor μBase μH
  have hScale : μBase = scale • μH := isMulLeftInvariant_eq_smul _ _
  have hScalePos : 0 < scale := haarScalarFactor_pos_of_isHaarMeasure μBase μH
  have hScale₀ : ((scale : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr hScalePos).ne'
  let σ : ℂ := (-1) ^ ((Φ \ Φ₀).filter
    (fun α => ¬ R.IsRealCartanRoot 𝔥 α ∧ ¬ R.IsImaginaryCartanRoot 𝔥 α)).card
  let ε : ℂ := (-1) ^ (ΦI).card
  let C := (S.card : ℂ) * (s.card : ℂ) * (σ * ε * c)
  have hσ : σ * σ = 1 := neg_one_pow_mul_self _
  have hC : C ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
      (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hc)
  refine ⟨C / (scale : ℝ), div_ne_zero hC hScale₀, ?_⟩
  intro f F hF hInt hExtend
  obtain ⟨B, hB, hLift⟩ := exists_continuous_fourierIntegrand hR h𝔥 hΦ ν f F hF hExtend hη
  let hInner := connectedRealPointsInnerType 𝔸 G R hR
  let D (h : H) : ℂ := Real.sqrt |R.weylDiscriminant (h : G)|
  let O (h : H) : ℂ := cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f
  let Δ := R.weylDenominator 𝔥 ΦI
  let phase (x : R.rhoCover 𝔥 ΦI) : ℂ := Δ x / (‖Δ x‖ : ℂ)
  let W (n : N) := imaginaryRhoCoverWeylHom hInner h𝔥 n hΦ
  let sign (n : N) := R.imaginarySignature 𝔥 ΦI ((ΦI).image (R.normalizerTransport hInner h𝔥 n))
  let ψ (x : R.rhoCover 𝔥 ΦI) : ℂ := ↑((ηI x)⁻¹)
  have hEval (x : R.rhoCover 𝔥 ΦI) (hx : R.IsRegular (x.val.1 : G)) :
      B x.val.1 = σ * (D x.val.1 * O x.val.1 * phase x * ψ x) := by
    obtain ⟨x₀, hx₀⟩ := R.rhoCoverProjection_surjective 𝔥 Φ₀ x.val.1
    change x₀.val.1 = x.val.1 at hx₀
    rw [fourierIntegrand_eq_on_regular hR h𝔥 hΦ hΦ₀ hI rfl hAdapt ν f F hExtend
      hTransfer B hLift x₀ x hx₀ hx, norm_weylDenominator_eq_sqrt_abs_discriminant h𝔥 hΦ₀, hx₀]
    simp only [D, O, phase, ψ, Δ, σ, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hD (n : N) (h : H) :
      R.weylDiscriminant (R.cartanConj 𝔥 n h : G) = R.weylDiscriminant (h : G) := by
    change R.weylDiscriminant ((n : G)⁻¹ * (h : G) * (n : G)) = _
    simpa only [inv_inv] using R.weylDiscriminant_conj hR ((n : G)⁻¹) (h : G)
  have hPhase (n : N) (x : R.rhoCover 𝔥 ΦI) :
      phase (W n x) = sign n * phase x := by
    have hSignNorm : ‖sign n‖ = 1 := by
      simp [sign, imaginarySignature, norm_pow]
    change Δ (W n x) / (‖Δ (W n x)‖ : ℂ) = _
    rw [show Δ (W n x) = sign n * Δ x from weylDenominator_imaginaryRhoCoverWeylHom
      hInner h𝔥 n hΦ x, norm_mul, hSignNorm, one_mul, mul_div_assoc]
  have hTranslate (n : N) (x : R.rhoCover 𝔥 ΦI) (hx : R.IsRegular (x.val.1 : G)) :
      B (R.cartanConj 𝔥 n x.val.1) =
        σ * (D x.val.1 * O x.val.1 * (sign n * phase x) * ψ (W n x)) := by
    have hx' : R.IsRegular ((W n x).val.1 : G) := by
      change R.weylDiscriminant (R.cartanConj 𝔥 n x.val.1 : G) ≠ 0
      rw [hD]
      exact hx
    rw [← show (W n x).val.1 = R.cartanConj 𝔥 n x.val.1 from rfl, hEval _ hx', hPhase]
    simp only [D, O, show (W n x).val.1 = R.cartanConj 𝔥 n x.val.1 from rfl, hD,
      cartanOrbitalIntegral_cartanConj hR h𝔥 n μ μH ν hν f]
  have hWeighted (x : R.rhoCover 𝔥 ΦI) (hx : R.IsRegular (x.val.1 : G)) :
      D x.val.1 * O x.val.1 * T x.val.1 =
        (σ * ε * c) * ∑ i ∈ s, B (R.cartanConj 𝔥 (a i) x.val.1) := by
    have hRoot (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ ΦI) : R.IsImaginaryCartanRoot 𝔥 α :=
      (Finset.mem_filter.mp hα).2
    have hd : Δ x ≠ 0 := imaginaryWeylDenominator_ne_zero_of_isRegular hR h𝔥 hRoot x hx
    have hn : (‖Δ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
    have hr : (‖Δ x‖ : ℂ) / Δ x = ε * phase x := by
      have h := Complex.mul_conj (Δ x)
      rw [conj_imaginaryWeylDenominator h𝔥 hRoot, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h
      change (‖Δ x‖ : ℂ) / Δ x = ε * (Δ x / (‖Δ x‖ : ℂ))
      change Δ x * (ε * Δ x) = (‖Δ x‖ : ℂ) ^ 2 at h
      field_simp
      linear_combination -h
    let A := ∑ i ∈ s, sign (a i) * ψ (W (a i) x)
    have hT : T x.val.1 = ε * phase x * (c * A) := by
      calc
        T x.val.1 = (Δ x * T x.val.1) / Δ x := by rw [mul_comm, mul_div_cancel_right₀ _ hd]
        _ = (‖Δ x‖ : ℂ) / Δ x * (c * A) := by rw [hExpansion x hx]; ring
        _ = _ := by rw [hr]
    rw [hT]
    simp only [A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTranslate (a i) x hx]
    calc
      _ = (σ * σ) * (D x.val.1 * O x.val.1 * (ε * phase x * (c *
          (sign (a i) * ψ (W (a i) x))))) := by rw [hσ, one_mul]
      _ = _ := by ring
  have hWeights : (fun h : H => D h * O h * ∑ n ∈ S, T (R.cartanConj 𝔥 n h)) =ᵐ[μH]
      fun h => (σ * ε * c) * ∑ n ∈ S, ∑ i ∈ s, B (R.cartanConj 𝔥 (n * a i) h) := by
    filter_upwards [R.ae_isRegular_cartanSubgroup hR h𝔥.1 μH] with h hh
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    obtain ⟨x, hx⟩ := R.rhoCoverProjection_surjective 𝔥 ΦI (R.cartanConj 𝔥 n h)
    change x.val.1 = R.cartanConj 𝔥 n h at hx
    have hx' : R.IsRegular (x.val.1 : G) := by
      change R.weylDiscriminant (x.val.1 : G) ≠ 0
      rw [hx, hD]
      exact hh
    simpa only [hx, cartanConj_mul, D, O, hD,
      cartanOrbitalIntegral_cartanConj hR h𝔥 n μ μH ν hν f h, Finset.mul_sum] using
      hWeighted x hx'
  have hProj := (continuous_rhoCoverProjection Φ).measurable.aemeasurable (μ := μCover)
  have hCoverInt : Integrable (fun x => F x * (↑((η x)⁻¹) : ℂ)) μCover := by
    apply hInt.norm.mono' (hF.mul (Units.continuous_val.comp hη.1.inv)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖F x * (↑((η x)⁻¹) : ℂ)‖ ≤ ‖F x‖
      rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hUnit, inv_one, mul_one]
  have hBaseInt : Integrable B μBase := by
    apply (integrable_map_measure hB.aestronglyMeasurable hProj).mpr
    change Integrable (fun x => B x.val.1) μCover
    simpa only [hLift] using hCoverInt
  have hHInt : Integrable B μH := by
    rw [hScale] at hBaseInt
    exact (integrable_smul_measure (c := (scale : ℝ≥0∞)) (by simp [hScalePos.ne'])
      ENNReal.coe_ne_top).mp hBaseInt
  have hIntW (n : N) : Integrable (fun h => B (R.cartanConj 𝔥 n h)) μH := by
    have h' : Integrable B (Measure.map (R.cartanConj 𝔥 n) μH) := by
      rwa [map_cartanConj_eq_self hR h𝔥]
    exact h'.comp_measurable (continuous_cartanConj n).measurable
  have hMapW (n : N) : (∫ h, B (R.cartanConj 𝔥 n h) ∂μH) = ∫ h, B h ∂μH := by
    rw [← integral_map (continuous_cartanConj n).measurable.aemeasurable hB.aestronglyMeasurable,
      map_cartanConj_eq_self hR h𝔥]
  have hCover : (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) =
      (scale : ℝ) * (∫ h, B h ∂μH) := by
    simp_rw [← hLift]
    change (∫ x, B (R.rhoCoverProjection 𝔥 Φ x) ∂μCover) = _
    rw [← integral_map hProj hB.aestronglyMeasurable, show Measure.map
      (R.rhoCoverProjection 𝔥 Φ) μCover = μBase from rfl, hScale,
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  change (∫ h : H, D h * O h * ∑ n ∈ S, T (R.cartanConj 𝔥 n h) ∂μH) = _
  rw [integral_congr_ae hWeights, integral_const_mul,
    integral_finsetSum S (fun n _ => integrable_finsetSum s (fun i _ => hIntW (n * a i)))]
  simp_rw [integral_finsetSum s (fun i _ => hIntW (_ * a i)), hMapW,
    Finset.sum_const, nsmul_eq_mul]
  rw [hCover]
  dsimp only [C]
  field_simp

end Langlands.RealReductive.RealReductiveGroup
