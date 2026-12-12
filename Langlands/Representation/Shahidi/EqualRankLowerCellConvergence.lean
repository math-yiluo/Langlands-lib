import Langlands.Representation.Shahidi.EqualRankLowerCellIntegral
import Langlands.Representation.Shahidi.IntertwiningPadicFunctional
import Langlands.Representation.GodementJacquet.SupercuspidalMatrixRationality

/-! # Convergence of the equal-rank lower-cell Mellin integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
  LocalFactor.PadicAbelian MeasureTheory RankinSelberg RankinSelberg.GLDeterminantDensity
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear (n + 1) F.Carrier) :=
  borel _
private local instance glBorel (n : ℕ) : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩

local notation "r" => n + 1
local notation "hr" => Nat.succ_pos n
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₂" => GeneralLinear ((n + 1) + (n + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "D" => twoBlocks r r hr hr
local notation "w" => blockWeyl r r F.Carrier
local notation "abv" => normalizedAbsoluteValue T

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)

/-- The two inducing coefficients at opposite arguments, before inserting
the determinant power. -/
def equalRankCoefficientProduct (g : G) : ℂ :=
  ℓ₁ (π₁ g v₁) * ℓ₂ (π₂ g⁻¹ v₂)

set_option maxHeartbeats 1500000 in
/-- A compact scalar-support cover gives one right convergence half-plane
for all Schwartz–Bruhat cutoffs of the coefficient product. -/
theorem equalRankCoefficientProduct_converges_on_right
    (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (hf : Continuous (equalRankCoefficientProduct F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂))
    (ω : ℂ) (hω : ∀ g : G,
      equalRankCoefficientProduct F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂ ((matrixUniformizer F n).val * g) =
        ω * equalRankCoefficientProduct F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂ g)
    (K : Set G) (hK : IsCompact K)
    (hS : Function.support (equalRankCoefficientProduct F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂) ⊆
      scalarSaturation K) :
    ∃ b : ℝ, ∀ s : ℂ, b < s.re → ∀ Φ : SchwartzBruhat Mat,
      Integrable (fun g : G => equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * Φ g.val)
        (equalRankExchangeHaar F n μ) := by
  let z := (matrixUniformizer F n).val
  have hz : abv z.val.det < 1 := matrixUniformizer_det_abs_lt_one F n
  obtain ⟨b, hb⟩ := exists_halfPlane_norm_matrixRatio_lt_one abv z hz ω 0
  obtain ⟨c, _, hc⟩ := padic_exists_weightedRestriction_eq_generalLinearHaar F T n μ
  refine ⟨b, fun s hs Φ => ?_⟩
  obtain ⟨_, hΦ⟩ := exists_laurent_matrixIntegral_quotient F z hz ω Φ _ hf hω K hK hS
  have ha := (hΦ (s - jpssShift n) (by
    rw [sub_add_cancel]
    simpa only [add_zero] using hb s hs)).1
  rw [sub_add_cancel] at ha
  change Integrable (GodementJacquet.matrixIntegrand abv Φ s
    (equalRankCoefficientProduct F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂)) (generalLinearHaar F.Carrier n) at ha
  rw [equalRankExchangeHaar, hc]
  apply Integrable.smul_measure_nnreal
  convert ha using 1
  funext g
  simp only [GodementJacquet.matrixIntegrand, equalRankExchangeMellinKernel,
    equalRankCoefficientProduct, PadicField.TopologicalData.determinantComplexPower_apply,
    PadicField.TopologicalData.determinantNorm_coe, determinantWeight, normalizedAbsoluteValue_apply]
  change ((T).normalizedAbs g.val.det : ℂ) ^ s * ℓ₁ (π₁ g v₁) * ℓ₂ (π₂ g⁻¹ v₂) * Φ g.val =
    Φ g.val * (ℓ₁ (π₁ g v₁) * ℓ₂ (π₂ g⁻¹ v₂)) * ((T).normalizedAbs g.val.det : ℂ) ^ s
  ring

set_option maxHeartbeats 2300000 in
/-- A smooth testing functional on the supercuspidal second factor supplies
the compact scalar-support cover. The first linear functional can be a
Whittaker functional. -/
theorem equalRankCoefficientProduct_supercuspidal_converges
    (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hsc : GeneralLinear.IsSupercuspidal π₂) (hi : π₂.IsIrreducible)
    (L₂ : SmoothDual π₂)
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂) :
    ∃ b : ℝ, ∀ s : ℂ, b < s.re → ∀ Φ : SchwartzBruhat Mat,
      Integrable (fun g : G => equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ L₂.val v₁ v₂ g * Φ g.val)
        (equalRankExchangeHaar F n μ) := by
  let := (T).generalLinearTopologicalGroup r
  let a := biSmoothCoefficient π₂ L₂ (⟨v₂, hπ₂ v₂⟩ : smoothVectors π₂)
  have ha : a ∈ biSmoothMatrixCoefficients π₂ :=
    Submodule.subset_span ⟨L₂, ⟨v₂, hπ₂ v₂⟩, rfl⟩
  obtain ⟨_, _, hsupport⟩ := exists_centralCharacter_compactScalarSupport T π₂ hsc hi
  obtain ⟨haCont, _, K, hK, hKS⟩ := hsupport ⟨a, ha⟩
  have hf : Continuous (equalRankCoefficientProduct F n π₁ π₂ ℓ₁ L₂.val v₁ v₂) :=
    (matrixCoefficient_isLocallyConstant π₁ ℓ₁ v₁ (hπ₁ v₁)).continuous.mul
      (haCont.comp continuous_inv)
  let ϖ := uniformizerUnit T
  let ω : ℂ := (ω₁ ϖ : ℂ) * (ω₂ ϖ : ℂ)⁻¹
  have hcov (g : G) :
      equalRankCoefficientProduct F n π₁ π₂ ℓ₁ L₂.val v₁ v₂ ((matrixUniformizer F n).val * g) =
        ω * equalRankCoefficientProduct F n π₁ π₂ ℓ₁ L₂.val v₁ v₂ g := by
    change ℓ₁ (π₁ (scalar ϖ * g) v₁) * L₂.val (π₂ ((scalar ϖ * g)⁻¹) v₂) =
      ω * (ℓ₁ (π₁ g v₁) * L₂.val (π₂ g⁻¹ v₂))
    have he : g⁻¹ * (scalar ϖ : G)⁻¹ = scalar ϖ⁻¹ * g⁻¹ := calc
      _ = g⁻¹ * scalar ϖ⁻¹ := by rw [map_inv]
      _ = _ := (Matrix.GeneralLinearGroup.scalar_commute ϖ⁻¹ g⁻¹).symm
    rw [mul_inv_rev, he]
    simp only [map_mul, Module.End.mul_apply]
    rw [hω₁ ϖ, hω₂ ϖ⁻¹]
    simp only [map_smul, smul_eq_mul, map_inv, Units.val_inv_eq_inv_val, ω]
    ring
  refine equalRankCoefficientProduct_converges_on_right F n π₁ π₂ ℓ₁ L₂.val v₁ v₂ μ hf ω hcov
    ((fun x : G => x⁻¹) '' K) (hK.image continuous_inv) ?_
  intro g hg
  have hg' : g⁻¹ ∈ Function.support a := by
    intro hg₀
    exact hg (show ℓ₁ (π₁ g v₁) * L₂.val (π₂ g⁻¹ v₂) = 0 from
      mul_eq_zero_of_right _ hg₀)
  obtain ⟨b, k, hk, hbk⟩ := hKS hg'
  refine ⟨b⁻¹, k⁻¹, ⟨k, hk, rfl⟩, ?_⟩
  have he := congrArg Inv.inv hbk
  rw [inv_inv, mul_inv_rev, ← map_inv scalar, ← Matrix.GeneralLinearGroup.scalar_commute b⁻¹ k⁻¹] at he
  exact he

local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "ρ" => pairRepresentation hr hr π₁ π₂

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
/-- Absolute convergence of the scalar Mellin slice allows the lower-cell
formula to test the weak integral against arbitrary linear functionals. -/
theorem equalRank_lowerCell_scalarIntegral_of_integrable
    (s : ℂ) (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (f : (T).ShahidiSourceSpace hr hr s π₁ π₂)
    (φ : Mat → ℂ) (hf : IsEqualRankLowerCellSeed F n π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : G₂ → V)
    (hA : HasIntertwiningIntegral r r ρ μ ((T).shahidiSourceEval hr hr s π₁ π₂ f) A)
    (Y : Mat) (hI : Integrable
      (fun g : G => equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * φ (Y + g.val))
        (equalRankExchangeHaar F n μ)) :
    pairFunctional ℓ₁ ℓ₂ (A (lower r r F.Carrier Y)) =
      (ω₁ (-1) : ℂ) * ∫ g : G,
        equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * φ (Y + g.val)
          ∂equalRankExchangeHaar F n μ := by
  let Λ := pairFunctional ℓ₁ ℓ₂
  let E := (T).shahidiSourceEval hr hr s π₁ π₂
  let y := lower r r F.Carrier Y
  let k (g : G) := equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * φ (Y + g.val)
  let a (X : Mat) := Λ (E f (w * intertwiningUnipotent r r F.Carrier X * y))
  have ha (X : Mat) (hX : X ∉ Set.range (Units.val : G → Mat)) : a X = 0 := by
    have hzero : E f (w * intertwiningUnipotent r r F.Carrier X * y) = 0 := by
      by_contra hn
      obtain ⟨q, Z, he⟩ := hf.2 _ hn
      rw [intertwiningUnipotent_equalRanks] at he
      exact hX (exists_gl_of_equalRankExchange_mul_lower hr q he)
    simp only [a, hzero, map_zero]
  obtain ⟨hi, he⟩ := equalRank_integral_invertedCoordinate F n μ a ha
  have hker : (fun g : G => equalRankDeterminantDensity F n g⁻¹ • a (g⁻¹).val) =
      fun g => (ω₁ (-1) : ℂ) * k g := by
    funext g
    simpa only [k, a, Λ, E, y, mul_assoc] using
      equalRank_exchangeScalarIntegrand_inverted F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ f φ hf.1 ω₁ hω g Y
  change (Integrable a μ ↔ Integrable (fun g : G =>
    equalRankDeterminantDensity F n g⁻¹ • a (g⁻¹).val) (equalRankExchangeHaar F n μ)) at hi
  change (∫ X, a X ∂μ) = ∫ g : G, equalRankDeterminantDensity F n g⁻¹ • a (g⁻¹).val
    ∂equalRankExchangeHaar F n μ at he
  rw [hker] at hi he
  have htest := hi.2 (hI.const_mul (ω₁ (-1) : ℂ))
  let f' : (T).shahidiSourceDomain hr hr s π₁ π₂ μ :=
    ⟨f, mem_intertwiningDomain.mpr ⟨A, hA⟩⟩
  let hμ := (T).isModulusScaling_padic hr hr μ
  let A' (g : G₂) := pairFlip.symm ((T).shahidiTargetEval hr hr s π₁ π₂
    ((T).shahidiIntertwining hr hr s π₁ π₂ hμ hπ₁ hπ₂ f') g)
  have hA' : HasIntertwiningIntegral r r ρ μ (E f) A' :=
    (T).hasIntegral_shahidiIntertwining hr hr s hμ hπ₁ hπ₂ f'
  let := (T).leviTopologicalGroup D
  have hEq := hA.unique ((T).leviCompactOpenCofinal D)
    (isSmooth_pairRepresentation hr hr hπ₁ hπ₂) hA'
  change Λ (A y) = (ω₁ (-1) : ℂ) * ∫ g : G, k g ∂equalRankExchangeHaar F n μ
  rw [hEq, ← integral_const_mul, ← he]
  exact (T).shahidiIntertwining_eval_linear hr hr s π₁ π₂ hμ hπ₁ hπ₂ f' y Λ htest

end Langlands.Shahidi
