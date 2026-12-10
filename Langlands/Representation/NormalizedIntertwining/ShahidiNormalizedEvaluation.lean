import Langlands.Representation.NormalizedIntertwining.ShahidiFlatNormalizedComparison

/-! # Shahidi's operator against the normalized numerator, for any Borel structure -/

noncomputable section

open scoped NNReal Polynomial

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance : TopologicalSpace F.Carrier := (T₀).topology
local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing T₀
local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance (r : ℕ) : NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  (T₀).generalLinearNonarchimedean r

variable {m n : ℕ}
  (π₀ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (π₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) hm hn
local notation "π" => Classification.twoBlockFactors hm hn π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "π'" => permutedBlocks (T := T₀) (B := B₀) τ π
local notation "b" => balancedTwoBlockParameter
local notation "W" => PiTensorProduct ℂ (Shahidi.pairCarrier π₁ π₀)

/-- The **balanced normalized value** of a source section `f` of Shahidi's model at the
parameter `z`: the value at `g`, read in Shahidi's swapped tensor order, of the numerator
`P.num (b z)` applied to `f` transported to the block picture at the balanced parameter
`b z`. -/
def balancedNormalizedValue (P : RationalFamily π π' id (permutedParameter (B := B₀) τ))
    (z : ℂ) (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier)
    (f : (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation) : W :=
  balancedShahidiTargetEvaluation π₀ π₁ z g
    (P.num (b z) ((balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm f))

set_option maxHeartbeats 1000000 in
/-- **Shahidi's operator against the normalized numerator.** Under the hypotheses of
`ShahidiFlatNormalizedComparisonStatement`, the comparison of Shahidi's intertwining integral
with the normalized numerator holds for every measurable structure on the field that is the
Borel structure of a topology `σ` equal to the canonical one, and for every measure on the
`(n + 1) × (m + 1)` matrices heterogeneously equal to the rectangular product of the self-dual
measure `ν`. -/
theorem exists_shahidiTargetEval_eq_normalized
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (P₀ P : RationalFamily π π' id (permutedParameter (B := B₀) τ))
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν τ π L e)
    (hU : IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν τ π P₀)
    (hclear : ∀ s : Fin 2 → ℂ,
      (normalizingNumerator T₀ τ L s * P₀.denAt s) • P.num s =
        (P.denAt s * normalizingDenominator T₀ τ L e s) • P₀.num s)
    (mF : MeasurableSpace F.Carrier) (hmF : mF = @borel F.Carrier (T₀).topology) :
    ∀ [MeasurableAdd₂ F.Carrier] [MeasurableMul F.Carrier]
      (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μ.IsAddLeftInvariant],
      HEq μ (@rectangularMeasure F.Carrier _ (T₀).topology (@borel F.Carrier (T₀).topology)
        ν.val (n + 1) (m + 1)) →
      ∀ hμ : Shahidi.IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ,
        ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ ≠ 0 ∧
        ∃ a : ℝ, ∀ z : ℂ, a < z.re →
          ∀ f : (T₀).shahidiSourceDomain hm hn z π₀.representation π₁.representation μ,
            ∀ g : GeneralLinear (m + 1 + (n + 1)) F.Carrier,
              (normalizingDenominator T₀ τ L e (b z) * P.denAt (b z)) •
                  (T₀).shahidiTargetEval hm hn z π₀.representation π₁.representation
                    ((T₀).shahidiIntertwining hm hn z π₀.representation π₁.representation hμ
                      π₀.isSmooth π₁.isSmooth f) g =
                (((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ * normalizingNumerator T₀ τ L (b z)) •
                  balancedNormalizedValue π₀ π₁ P z g f.val := by
  subst hmF
  intro _ _ μ _ hμeq hμ
  have hμ' := eq_of_heq hμeq
  subst hμ'
  have hex := shahidiFlatNormalizedComparison π₀ π₁ ψ ν ω L e P₀ P hω hL hU hclear
  obtain ⟨hc, ⟨a, ha⟩, -, -⟩ := hex
  refine ⟨hc, a, fun z hz f g => ?_⟩
  have hf := ha z hz f.val
  obtain ⟨hf', hg⟩ := hf
  exact hg g

/-- **Flat families.** Under the hypotheses of `ShahidiFlatNormalizedComparisonStatement`, the
denominator of `P` is entire on the balanced parameter line, and on every flat family of source
sections the balanced normalized value at `g` is a finite combination of fixed vectors with
entire coefficients. -/
theorem balancedNormalizedValue_flat
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (P₀ P : RationalFamily π π' id (permutedParameter (B := B₀) τ))
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν τ π L e)
    (hU : IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν τ π P₀)
    (hclear : ∀ s : Fin 2 → ℂ,
      (normalizingNumerator T₀ τ L s * P₀.denAt s) • P.num s =
        (P.denAt s * normalizingDenominator T₀ τ L e s) • P₀.num s) :
    Differentiable ℂ (fun z : ℂ => P.denAt (b z)) ∧
      ∀ f : ∀ z : ℂ, (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation,
        IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f →
        ∀ g : GeneralLinear (m + 1 + (n + 1)) F.Carrier,
          ∃ (d : ℕ) (w : Fin d → W) (h : Fin d → ℂ → ℂ),
            (∀ i, Differentiable ℂ (h i)) ∧
              ∀ z : ℂ, balancedNormalizedValue π₀ π₁ P z g (f z) = ∑ i, h i z • w i := by
  have hex := shahidiFlatNormalizedComparison π₀ π₁ ψ ν ω L e P₀ P hω hL hU hclear
  obtain ⟨-, -, hden, hflat⟩ := hex
  exact ⟨hden, hflat⟩

end Langlands.NormalizedIntertwining
