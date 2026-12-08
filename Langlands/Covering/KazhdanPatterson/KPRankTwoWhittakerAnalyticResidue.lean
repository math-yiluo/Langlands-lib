import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerCoefficient
import Langlands.Global.HeckeNormPower
import Mathlib.Analysis.Meromorphic.Basic

/-! # The residue at an exceptional parameter of the finite Whittaker expression -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global
open scoped Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]

local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A
local notation "Torus" => kpAdelicTorusPreimage (K := K) (n := n) (r := 2) (A := A)
local notation "proj" => kpNumberFieldAdelicProjection (K := K) (n := n) (r := 2) (A := A)

/-- The residue of the finite Whittaker expression on an unramified line through
    an exceptional quasicharacter. The coordinate `z` is the exponent difference
    for the positive root, so the root-power Hecke character is `‖·‖^(1 + n z)`.
    The source twists by `s α` with `z = 2 s`, so its residue in `s` is the limit
    of `(z / 2) Φ(z)`. -/
def IsKPRankTwoWhittakerAnalyticResidue (D : Datum)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, proj D (lift γ) = AdelicGL.rational K 2 γ})
    (infiniteWeight : ℂ → (Fin 2 → Kˣ) → ℂ)
    (localIntegral : ℂ → Torus D → (Fin 2 → Kˣ) → FinitePlace K → ℂ)
    (ρ : Torus D → ℂ) : Prop :=
  ∃ (Φ : ℂ → Torus D → ℂ) (b : ℝ),
    (∀ h, Meromorphic (fun z => Φ z h)) ∧
    (∀ z : ℂ, b < z.re → ∀ h,
      Φ z h = kpRankTwoFiniteWhittakerCoefficient (K := K) (n := n) (A := A)
        D σ (HeckeCharacter.normPower K (1 + (n : ℂ) * z))
        (infiniteWeight z) (localIntegral z h)) ∧
    ∀ h, Tendsto (fun z : ℂ => (z / 2) * Φ z h) (𝓝[≠] 0) (𝓝 (ρ h))

end Langlands.KazhdanPatterson
