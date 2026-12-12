import Langlands.Representation.Shahidi.EqualRankMellinContinuation
import Langlands.Representation.Shahidi.EqualRankZetaUnfolding
import Langlands.Representation.Shahidi.EqualRankPrincipalOrbitMass

/-! # The common half-plane for the unfolded Whittaker zeta integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis MeasureTheory
open QuotientIntegration RankinSelberg Whittaker LocalFactor.PadicAbelian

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
private local instance fieldMeasurableAdd : MeasurableAdd₂ F.Carrier := ⟨continuous_add.measurable⟩
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "N" => upperUnipotent (n + 1) F.Carrier
local notation "Q" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier)
local notation "Row" => Fin (n + 1) → F.Carrier
local notation "q" => PadicField.TopologicalData.residueCardinality T
local notation "abv" => normalizedAbsoluteValue T
local notation "z" => Subtype.val (matrixUniformizer F n)

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

/-- The exchange Mellin kernel with a JPSS row test in the inverted
matrix coordinate. -/
def equalRankExchangeRowIntegrand (s : ℂ) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (v₁ : V₁) (v₂ : V₂) (Φ : SchwartzBruhat Row) (g : G) : ℂ :=
  equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * Φ (lastRow g)

variable (ν : AdditiveHaarMeasure F.Carrier)

local notation "η" => equalRankExchangeHaar F n (rectangularMeasure ν r r)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
/-- The forward exchange integral agrees with the rational continuation of
the actual Whittaker zeta integral on the common central contraction domain. -/
theorem exists_equalRankZetaContinuation_of_exchange
    (dn : Measure N) [SFinite dn] [dn.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dn]
    (μ : Measure Q) (hμ : IsCompatible N η dn μ)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ℓ₁ : glFunctionals ψ n π₁) (ℓ₂ : glFunctionals ψ n π₂)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsAdmissible π₂)
    (hsc : GeneralLinear.IsSupercuspidal π₂) (hirr : π₂.IsIrreducible)
    (hc : ∀ K : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ K)
    (b : InvariantPositiveForm π₂) (hb : IsWhittakerPairingNormalized ψ n π₂ b ℓ₂ dn)
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)
    (v₁ : V₁) (v₂ w : V₂) (h₂ : ℓ₂.val v₂ ≠ 0) (Φ : SchwartzBruhat Row) :
    let ω := (ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹
    let L₂ := hermitianDualWhittakerFunctional F n π₂ ψ ℓ₂ b hπ₂ hc
    let W := modelMap π₁ ℓ₁ v₁
    let W' := modelMap (smoothContragredient π₂) L₂ (b.toSmoothDual hπ₂.1 w)
    ∃ R : RatFunc ℂ,
      HasRationalContinuation q
        (equalRankModelIntegral ψ abv μ π₁ (smoothContragredient π₂) ℓ₁ L₂ W W' Φ) R ∧
      ∀ s : ℂ, ‖ω * determinantWeight abv z s‖ < 1 →
        Integrable (equalRankExchangeRowIntegrand F n π₁ π₂ s ℓ₁.val (b.rightFunctional w)
          v₁ v₂ Φ) η ∧
        RationalEvaluation.RegularAt R (spectralPoint q s) ∧
        (∫ g, equalRankExchangeRowIntegrand F n π₁ π₂ s ℓ₁.val (b.rightFunctional w)
            v₁ v₂ Φ g ∂η) = ℓ₂.val v₂ * RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R := by
  let ω := (ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹
  let L₂ := hermitianDualWhittakerFunctional F n π₂ ψ ℓ₂ b hπ₂ hc
  let W := modelMap π₁ ℓ₁ v₁
  let W' := modelMap (smoothContragredient π₂) L₂ (b.toSmoothDual hπ₂.1 w)
  let I := equalRankModelIntegral ψ abv μ π₁ (smoothContragredient π₂) ℓ₁ L₂ W W' Φ
  let Fₛ (s : ℂ) := equalRankExchangeRowIntegrand F n π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂ Φ
  change ∃ R, HasRationalContinuation q I R ∧ ∀ s : ℂ, ‖ω * determinantWeight abv z s‖ < 1 →
    Integrable (Fₛ s) η ∧ RationalEvaluation.RegularAt R (spectralPoint q s) ∧
      (∫ g, Fₛ s g ∂η) = ℓ₂.val v₂ * RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R
  let : (η).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν n
  let f := equalRankCoefficientProduct F n π₁ π₂ ℓ₁.val (b.rightFunctional w) v₁ v₂
  have hf : HasExchangeMellinCoefficient F n ω f :=
    hasExchangeMellinCoefficient_of_supercuspidal F n π₁ π₂ hπ₁ hπ₂.1 hsc hirr
      ℓ₁.val (b.toSmoothDual hπ₂.1 w) v₁ v₂ hω₁ hω₂
  obtain ⟨R₀, hR₀⟩ := exists_equalRankRowMellinContinuation F n
    (rectangularMeasure ν r r) ω f hf Φ
  let C := RatFunc.C ((ℓ₂.val v₂)⁻¹)
  let R := C * R₀
  have hpoint (s : ℂ) (hs : ‖ω * determinantWeight abv z s‖ < 1) :
      Integrable (Fₛ s) η ∧ RationalEvaluation.RegularAt R (spectralPoint q s) ∧
        I s = RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R ∧
        (∫ g, Fₛ s g ∂η) = ℓ₂.val v₂ * I s := by
    have he : Fₛ s = fun g => f g * determinantWeight abv g s * Φ (lastRow g) := by
      funext g
      change equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂ g *
        Φ (lastRow g) = _
      rw [equalRankExchangeMellinKernel_eq_product F n π₁ π₂]
    obtain ⟨hI, hreg, hval⟩ := he ▸ hR₀ s hs
    have hunfold := (equalRankExchangeMellin_eq_zeta F n π₁ π₂ ψ η dn μ hμ
      ℓ₁ ℓ₂ b hπ₂ hc hb s v₁ v₂ w h₂ Φ hI).2
    change (∫ g, Fₛ s g ∂η) = ℓ₂.val v₂ * I s at hunfold
    have hC : RationalEvaluation.RegularAt C (spectralPoint q s) := by
      change (RatFunc.C ((ℓ₂.val v₂)⁻¹)).denom.eval (spectralPoint q s) ≠ 0
      rw [RatFunc.denom_C, Polynomial.eval_one]
      exact one_ne_zero
    refine ⟨hI, RationalEvaluation.RegularAt.mul hC hreg, ?_, hunfold⟩
    change I s = RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) (C * R₀)
    rw [RationalEvaluation.eval_mul hC hreg, show C = RatFunc.C ((ℓ₂.val v₂)⁻¹) from rfl,
      RatFunc.eval_C, RingHom.id_apply, ← hval, hunfold, inv_mul_cancel_left₀ h₂]
  obtain ⟨B, hB⟩ := exists_halfPlane_norm_matrixRatio_lt_one abv z
    (matrixUniformizer_det_abs_lt_one F n) ω 0
  refine ⟨R, ⟨B, fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨_, hreg, hev, _⟩ := hpoint s (by simpa only [add_zero] using hB s hs)
    exact ⟨hreg, hev⟩
  · obtain ⟨hi, hreg, hev, hvalue⟩ := hpoint s hs
    exact ⟨hi, hreg, by rwa [hev] at hvalue⟩

end Langlands.Shahidi
