import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal

/-! # The finite Whittaker coefficient in the rank-two example -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u w

/-- The local Jacquet factor in the rank-two example. For the source, `u` is the
    lifted upper root parametrization, `μ` is the Haar measure self-dual for `ψ`,
    `w₀` is the specified lift of the longest Weyl element, and `h` right-translates
    the section `f₀`. -/
def kpRankTwoWhittakerLocalJacquetIntegral
    {F : Type u} [Field F] [MeasurableSpace F] {E : Type w} [Group E]
    (u : Multiplicative F →* E) (ψ : AddChar F Circle) (μ : Measure F)
    (f₀ : E → ℂ) (η w₀ h : E) : ℂ :=
  ∫ x, ((ψ (-x) : Circle) : ℂ) * f₀ (η * w₀ * u (Multiplicative.ofAdd x) * h) ∂μ

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]

/-- The convergent expression for `Ψ_f` in §II.3, p. 130. `χ` is the root-power
    Hecke character `ω_α^n`, `infiniteWeight` gives `ω_∞ μ_∞`, and `localIntegral`
    gives the local Jacquet factors for a fixed section and translate. The rational
    lift has projection `AdelicGL.rational`. The cosets use `H*_k / H*_{n,k}` as in
    §II.1, with the scalar-center factor absorbed at `c = 0`. -/
def kpRankTwoFiniteWhittakerCoefficient
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ})
    (χ : HeckeCharacter K)
    (infiniteWeight : (Fin 2 → Kˣ) → ℂ)
    (localIntegral : (Fin 2 → Kˣ) → FinitePlace K → ℂ) : ℂ :=
  (HeckeEulerProduct.inverseEulerProduct χ 1)⁻¹ *
    ∑' q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
      infiniteWeight q.out * ∏' v, localIntegral q.out v

end Langlands.KazhdanPatterson
