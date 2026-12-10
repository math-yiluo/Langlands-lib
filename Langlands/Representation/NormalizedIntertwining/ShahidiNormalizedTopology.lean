import Langlands.Representation.NormalizedIntertwining.ShahidiNormalizedEvaluation
import Langlands.Global.GeneralLinearResidualBlockSwapFiniteNormalizationData

/-! # Shahidi's operator against the normalized numerator, through the underlying representations -/

noncomputable section

open scoped NNReal Polynomial

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe u

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {m n : ℕ}

local notation "T₀" => K.canonicalTopologicalData
local instance : TopologicalSpace K.Carrier := (T₀).topology
local instance : ValuativeRel K.Carrier := (T₀).valuativeRel
local instance : IsNonarchimedeanLocalField K.Carrier := (T₀).localField
local instance : IsTopologicalRing K.Carrier := isTopologicalRing T₀
local instance : SecondCountableTopology K.Carrier := (T₀).secondCountableTopology
local instance (r : ℕ) : NonarchimedeanGroup (GeneralLinear r K.Carrier) :=
  (T₀).generalLinearNonarchimedean r
local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "τ₂" => (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
local notation "b" => balancedTwoBlockParameter

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) hm hn

/-- The balanced normalized value of `ShahidiNormalizedEvaluation`, with its source and target
written through the underlying representations `π₀.obj`, `π₁.obj`. -/
def repNormalizedValue (π₀ : SmoothRep.{0, u, u} ℂ (GeneralLinear (m + 1) K.Carrier))
    (π₁ : SmoothRep.{0, u, u} ℂ (GeneralLinear (n + 1) K.Carrier))
    (Q : RationalFamily (Classification.twoBlockFactors hm hn π₀ π₁)
      (permutedBlocks (T := T₀) (B := B₀) τ₂ (Classification.twoBlockFactors hm hn π₀ π₁)) id
      (permutedParameter (B := B₀) τ₂))
    (z : ℂ) (g : GeneralLinear (m + 1 + (n + 1)) K.Carrier)
    (f : (T₀).ShahidiSourceSpace hm hn z π₀.obj.ρ π₁.obj.ρ) :
    PiTensorProduct ℂ (Shahidi.pairCarrier π₁.obj.V π₀.obj.V) :=
  balancedNormalizedValue π₀ π₁ Q z g f

set_option maxHeartbeats 1000000 in
/-- **Shahidi's operator against the normalized numerator, through the underlying
representations.** The conclusion of `exists_shahidiTargetEval_eq_normalized`, with Shahidi's
operator written for the underlying representations `π₀.obj.ρ`, `π₁.obj.ρ` and arbitrary proofs
`h₀`, `h₁` of their smoothness for the canonical topology. -/
theorem exists_shahidiTargetEval_eq_repNormalizedValue
    (π₀ : SmoothRep.{0, u, u} ℂ (GeneralLinear (m + 1) K.Carrier))
    (π₁ : SmoothRep.{0, u, u} ℂ (GeneralLinear (n + 1) K.Carrier))
    (ψ : UnitaryAdditiveCharacter K.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (ω : Fin 2 → (K.Carrierˣ →* ℂˣ))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (Q₀ Q : RationalFamily (Classification.twoBlockFactors hm hn π₀ π₁)
      (permutedBlocks (T := T₀) (B := B₀) τ₂ (Classification.twoBlockFactors hm hn π₀ π₁)) id
      (permutedParameter (B := B₀) τ₂))
    (hω : ∀ i, Classification.HasScalarCharacter
        (Classification.twoBlockFactors hm hn π₀ π₁ i).representation GeneralLinear.scalar (ω i))
    (hQ : IsNormalizedPresentationWith.{u, u} K ψ ν τ₂ (Classification.twoBlockFactors hm hn π₀ π₁)
      L e Q₀ Q)
    (h₀ : @IsSmooth ℂ (GeneralLinear (m + 1) K.Carrier) π₀.obj.V _ _ _ _
      ((T₀).generalLinearTopology (m + 1)) π₀.obj.ρ)
    (h₁ : @IsSmooth ℂ (GeneralLinear (n + 1) K.Carrier) π₁.obj.V _ _ _ _
      ((T₀).generalLinearTopology (n + 1)) π₁.obj.ρ)
    (mF : MeasurableSpace K.Carrier) (hmF : mF = @borel K.Carrier (T₀).topology) :
    ∀ [MeasurableAdd₂ K.Carrier] [MeasurableMul K.Carrier]
      (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) K.Carrier)) [μ.IsAddLeftInvariant],
      HEq μ (@rectangularMeasure K.Carrier _ (T₀).topology (@borel K.Carrier (T₀).topology)
        ν.val (n + 1) (m + 1)) →
      ∀ hμ : Shahidi.IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ,
        ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ ≠ 0 ∧
        ∃ a : ℝ, ∀ z : ℂ, a < z.re →
          ∀ f : (T₀).shahidiSourceDomain hm hn z π₀.obj.ρ π₁.obj.ρ μ,
            ∀ g : GeneralLinear (m + 1 + (n + 1)) K.Carrier,
              (normalizingDenominator T₀ τ₂ L e (b z) * Q.denAt (b z)) •
                  (T₀).shahidiTargetEval hm hn z π₀.obj.ρ π₁.obj.ρ
                    ((T₀).shahidiIntertwining hm hn z π₀.obj.ρ π₁.obj.ρ hμ h₀ h₁ f) g =
                (((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ * normalizingNumerator T₀ τ₂ L (b z)) •
                  repNormalizedValue π₀ π₁ Q z g f.val := by
  intro i₁ i₂ μ i₃ hμeq hμ
  have hex := exists_shahidiTargetEval_eq_normalized π₀ π₁ ψ ν ω L e Q₀ Q hω hQ.1 hQ.2.1 hQ.2.2
    mF hmF
  exact hex μ hμeq hμ

end Langlands.NormalizedIntertwining
