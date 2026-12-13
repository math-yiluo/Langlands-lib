import Langlands.Representation.Shahidi.RectangularExchangeProduct

/-! # Evaluation of the exchanged weak intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker
open scoped NNReal ENNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance matrixSecondCountable (a b : ℕ) :
    SecondCountableTopology (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → F.Carrier))
private local instance matrixBorel (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → F.Carrier))
private local instance glTopologicalGroup (k : ℕ) :
    IsTopologicalGroup (GeneralLinear k F.Carrier) := (T).generalLinearTopologicalGroup k
private local instance glSecondCountable (k : ℕ) :
    SecondCountableTopology (GeneralLinear k F.Carrier) := (T).generalLinearSecondCountableTopology k
private local instance glMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k F.Carrier) := borel _
private local instance glBorel (k : ℕ) : BorelSpace (GeneralLinear k F.Carrier) := ⟨rfl⟩

variable (m d : ℕ)

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "n" => (d + 1 + m)
local notation "bRank" => (d + 1 + (m + 1))
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "Gb" => GeneralLinear (d + 1 + (m + 1)) F.Carrier
local notation "Gt" => GeneralLinear ((m + 1) + (d + 1 + (m + 1))) F.Carrier
local notation "YMat" => Matrix (Fin (d + 1)) (Fin (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "Front" => Matrix (Fin (d + 1 + (m + 1))) (Fin (m + 1)) F.Carrier
local notation "w" => blockWeyl r bRank F.Carrier
local notation "w₀" => blockWeyl c r F.Carrier
local notation "hr" => Nat.succ_pos m
local notation "hbRank" => Nat.succ_pos (d + 1 + m)

/-- The second block argument after applying Whittaker equivariance in the
extra upper radical. -/
def rectangularExchangeSecondArgument (g : G) (X : XMat) : Gb :=
  blockSum ((1 : GeneralLinear c F.Carrier), g) * lower c r F.Carrier X * w₀

theorem continuous_rectangularExchangeSecondArgument :
    Continuous (fun x : G × XMat => rectangularExchangeSecondArgument F m d x.1 x.2) := by
  have hB : Continuous (fun x : G × XMat => blockSum ((1 : GeneralLinear c F.Carrier), x.1)) :=
    GeneralLinear.blockSumContinuous.continuous.comp (continuous_const.prodMk continuous_fst)
  exact (hB.mul ((continuous_lower c r F.Carrier).comp continuous_snd)).mul continuous_const

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (d + 1 + (m + 1)) F.Carrier) V₂)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)

/-- The complementary determinant power and the two coefficients after
integrating the affine cutoff variables. -/
def rectangularExchangeMellinKernel (s : ℂ) (g : G) (X : XMat) : ℂ :=
  ((T).determinantComplexPower r ((c : ℂ) / 2 - s) g : ℂ) *
    ℓ₁ (π₁ g⁻¹ v₁) * ℓ₂ (π₂ (rectangularExchangeSecondArgument F m d g X) v₂)

private theorem continuous_determinantComplexPower_coe (t : ℂ) :
    Continuous (fun g : G => ((T).determinantComplexPower r t g : ℂ)) := by
  let z := LocalFactor.spectralParameter (T).residueCardinality (T).residueCardinality_real_pos t
  exact Units.continuous_val.comp (((T).continuous_unramifiedCharacter z).comp
    ((T).generalLinearDeterminant r).continuous)

theorem continuous_rectangularExchangeMellinKernel (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (s : ℂ) :
    Continuous (fun x : G × XMat => rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ ℓ₂ v₁ v₂ s x.1 x.2) :=
  (((continuous_determinantComplexPower_coe F m _).comp continuous_fst).mul
    ((matrixCoefficient_isLocallyConstant π₁ ℓ₁ v₁ (hπ₁ v₁)).continuous.comp continuous_fst.inv)).mul
      ((matrixCoefficient_isLocallyConstant π₂ ℓ₂ v₂ (hπ₂ v₂)).continuous.comp
        (continuous_rectangularExchangeSecondArgument F m d))

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)

local notation "μY" => rectangularMeasure ν c r
local notation "μM" => rectangularMeasure ν r r
local notation "μF" => rectangularMeasure ν bRank r
local notation "η" => rectangularExchangePivotHaar F m ν

/-- The cutoff with the source Jacquet character. -/
def rectangularExchangePhasedCutoff (φ : Front → ℂ) (Z : Front) : ℂ :=
  ψ.complex (-(Z (Fin.last n) 0)) * φ Z

theorem continuous_rectangularExchangePhasedCutoff (φ : SchwartzBruhat Front) :
    Continuous (rectangularExchangePhasedCutoff F m d ψ φ) := by
  have h : Continuous (fun Z : Front => Z (Fin.last n) (0 : Fin r)) :=
    (continuous_apply (0 : Fin r)).comp (continuous_apply (Fin.last n))
  exact (ψ.continuous_complex.comp h.neg).mul φ.continuous

variable (s : ℂ) (L₂ : glFunctionals ψ (d + 1 + m) π₂)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hbRank s π₁ π₂
local notation "ρ" => pairRepresentation hr hbRank π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "Λ" => pairFunctional ℓ₁ L₂.val
set_option quotPrecheck false in
local notation "δ[" g "]" => ((T).determinantNorm r g : ℝ≥0) ^ c

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3700 in
set_option synthInstance.maxHeartbeats 140000 in
/-- At each fixed target column, the weak intertwining integral integrated
in the square target coordinate is a product of the source Fourier value
and a complementary Mellin integral on the pivot group. -/
theorem rectangularExchange_testedIntegral
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (X : XMat)
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : SchwartzBruhat Front)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : Gt → V) (hA : HasIntertwiningIntegral r bRank ρ μF (E f) A)
    (L : SmoothDual ρ) (hL : L.val = Λ)
    (hI : Integrable (fun g => rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ s g X) η) :
    let J (B : Mat) := Λ (A (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)))
    Integrable J μM ∧
      (∫ B, J B ∂μM) = (ω₁ (-1) : ℂ) *
        (∫ g, rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ s g X ∂η) *
        ∫ Z, rectangularExchangePhasedCutoff F m d ψ φ Z ∂μF := by
  dsimp only
  let a := (ω₁ (-1) : ℂ)
  let W (g : G) := rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ s g X
  let k := rectangularExchangePhasedCutoff F m d ψ φ
  let δc (g : G) : ℂ := ((δ[g] : ℝ) : ℂ)
  let q (g : G) := a * W g / δc g
  let U (B : Mat) := w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)
  let H (z : (YMat × Mat) × Mat) :=
    Λ (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows z.1.1 z.2) * U z.1.2))
  have hδ (g : G) : δc g ≠ 0 := by
    change (((δ[g] : ℝ) : ℂ)) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast pow_ne_zero c ((T).determinantNorm r g).ne_zero)
  have hq : (fun g => δc g * q g) = fun g => a * W g := by
    funext g
    dsimp only [q]
    rw [mul_div_left_comm, div_self (hδ g), mul_one]
  have hδm : Measurable δc := by
    change Measurable (fun g : G => (((δ[g] : ℝ) : ℂ)))
    have h := Units.continuous_val.comp ((T).determinantNormContinuous r).continuous
    exact (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (h.pow c))).measurable
  have hqm : Measurable q := (measurable_const.mul
    ((continuous_rectangularExchangeMellinKernel F m d π₁ π₂ ℓ₁ L₂.val v₁ v₂ hπ₁ hπ₂ s).comp
      (continuous_id.prodMk continuous_const)).measurable).div hδm
  have hk := continuous_rectangularExchangePhasedCutoff F m d ψ φ
  have hki : Integrable k μF := hk.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hprod := rectangularExchange_affine_productIntegral F m d ν X q k hqm hk.measurable hki
    (show Integrable (fun g => δc g * q g) η by rw [hq]; exact hI.const_mul a)
  have hinv := rectangularExchange_integral_pivot F m ((μY).prod μM) ν H (by
    intro z hz
    exact (congrArg Λ (rectangularExchange_eval_singular F m d π₁ π₂ s v₁ v₂ f φ hf
      z.1.1 z.2 X z.1.2 hz)).trans (map_zero Λ))
  have he : (fun z : (YMat × Mat) × G => equalRankDeterminantDensity F m z.2 • H (z.1, z.2.val)) =
      rectangularExchangeAffineIntegrand F m d X q k := by
    funext z
    rcases z with ⟨⟨Y, B⟩, g⟩
    simp only [H, U, rectangularExchangeAffineIntegrand, rectangularExchangeAffineEquiv_apply]
    rw [rectangularExchange_scalarIntegrand_whittaker F m d π₁ π₂ s v₁ v₂ ψ ℓ₁ L₂ f φ hf ω₁ hω]
    change ((equalRankDeterminantDensity F m g : ℝ) : ℂ) * _ = _
    have hweight := rectangularExchangeWeight_mul_density F m d s g
    change (((equalRankDeterminantDensity F m g : ℝ) : ℂ) * δc g) *
      rectangularExchangeWeight F m d s g = _ at hweight
    have hqg : q g = ((equalRankDeterminantDensity F m g : ℝ) : ℂ) * a *
        rectangularExchangeWeight F m d s g * ℓ₁ (π₁ g⁻¹ v₁) *
        L₂.val (π₂ (rectangularExchangeSecondArgument F m d g X) v₂) := by
      dsimp only [q]
      apply (div_eq_iff (hδ g)).2
      unfold W rectangularExchangeMellinKernel
      rw [← hweight]
      ring
    rw [hqg]
    change _ = _ * (ψ.complex (-(((w₀⁻¹).val * rectangularExchangeLower Y g X B) (Fin.last n) 0)) *
      φ ((w₀⁻¹).val * rectangularExchangeLower Y g X B))
    unfold rectangularExchangeSecondArgument
    ring
  change (Integrable H (((μY).prod μM).prod μM) ↔ Integrable _ (((μY).prod μM).prod η)) ∧ _ at hinv
  rw [he] at hinv
  have hH := hinv.1.mpr hprod.1
  let e : Mat × (YMat × Mat) ≃ᵐ (YMat × Mat) × Mat :=
    MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Mat))
  have heP : MeasurePreserving e ((μM).prod ((μY).prod μM)) (((μY).prod μM).prod μM) :=
    ((Measure.measurePreserving_swap (μ := μM) (ν := μY)).prod (MeasurePreserving.id μM)).comp
      (measurePreserving_prodAssoc μM μY μM).symm
  have hJp := heP.integrable_comp_of_integrable hH
  have hJ (B : Mat) : (∫ z : YMat × Mat, H (e (B, z)) ∂(μY).prod μM) = Λ (A (U B)) := by
    let t (Z : Front) := Λ (E f (w * intertwiningUnipotent r bRank F.Carrier Z * U B))
    change (∫ z : YMat × Mat, t (exchangeJoinRows z.1 z.2) ∂(μY).prod μM) = _
    have hp := measurePreserving_exchangeJoinRowsEquiv («r» := r) («c» := c) (t := r) ν
    have hw := (hA (U B) L).2
    rw [hL] at hw
    change (∫ Z, t Z ∂μF) = _ at hw
    calc
      _ = ∫ z : YMat × Mat, t (exchangeJoinRowsEquiv z) ∂(μY).prod μM := by
        apply integral_congr_ae
        filter_upwards [] with ⟨Y, H⟩
        rw [exchangeJoinRowsEquiv_apply]
      _ = ∫ Z, t Z ∂μF := hp.integral_comp' t
      _ = Λ (A (U B)) := hw
  have hJint : Integrable (fun B => Λ (A (U B))) μM := by
    exact hJp.integral_prod_left.congr (Filter.Eventually.of_forall hJ)
  refine ⟨hJint, ?_⟩
  calc
    (∫ B, Λ (A (U B)) ∂μM) = ∫ z : Mat × (YMat × Mat), H (e z) ∂(μM).prod ((μY).prod μM) := by
      change _ = ∫ z, (H ∘ e) z ∂(μM).prod ((μY).prod μM)
      rw [integral_prod _ hJp]
      exact integral_congr_ae (Filter.Eventually.of_forall fun B => (hJ B).symm)
    _ = ∫ z, H z ∂((μY).prod μM).prod μM := heP.integral_comp' H
    _ = (∫ g, δc g * q g ∂η) * ∫ Z, k Z ∂μF := hinv.2.trans hprod.2
    _ = a * (∫ g, W g ∂η) * ∫ Z, k Z ∂μF := by rw [hq, integral_const_mul]

end Langlands.Shahidi
