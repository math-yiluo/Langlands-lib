import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction

/-! # The residue conditions in the rank-two Whittaker calculation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.Global

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]

local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A
local notation "Torus" => kpAdelicTorusPreimage (K := K) (n := n) (r := 2) (A := A)
local notation "PowerTorus" => kpPowerCenterPreimage (K := K) (n := n) (r := 2) (A := A)
local notation "proj" => kpNumberFieldAdelicProjection (K := K) (n := n) (r := 2) (A := A)

/-- The finite-place absolute value of the unique positive root on the projection
    of a covered rank-two adelic torus element. -/
def kpRankTwoFiniteRootNorm (D : Datum) (h : Torus D) (v : FinitePlace K) : ℝ :=
  let g := AdelicGL.finite K 2 (proj D h.val)
  let a : FiniteCompletion K v := (g 0 0) v
  let b : FiniteCompletion K v := (g 1 1) v
  ‖a / b‖

/-- The support and equivariance conditions of Theorem II.3.1 for the rank-two
    residue at `ω'`, with `c = 0`. In the equivariance condition both torus
    arguments have identity projection at the archimedean places and their
    quotient lies in the covered power torus. -/
def HasKPRankTwoWhittakerResidueProperties (D : Datum)
    (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, proj D (σ γ) = AdelicGL.rational K 2 γ)
    (S : Finset (FinitePlace K)) (ω' : PowerTorus D 0 →* ℂˣ) (ρ : Torus D → ℂ) : Prop :=
  let ωw := kpEisensteinWeylCharacter (K := K) (n := n) (r := 2) (A := A) D 0 σ hσ Fin.revPerm ω'
  let isFinite (h : Torus D) := AdelicGL.infinite K 2 (proj D h.val) = 1
  let rootNorm := kpRankTwoFiniteRootNorm (K := K) (n := n) (A := A) D
  ∃ (c c' : FinitePlace K → ℝ),
    (∀ v, 0 < c v ∧ 0 < c' v) ∧
    (∀ v ∉ S, c v = 1 ∧ c' v = 1) ∧
    (∀ h, (∃ v, c' v < rootNorm h v) → ρ h = 0) ∧
    ∀ h₁ h₂, isFinite h₁ → isFinite h₂ →
      ∀ hd : (h₁ * h₂⁻¹).val ∈ PowerTorus D 0,
        (∀ v, rootNorm h₁ v ≤ c v ∧ rootNorm h₂ v ≤ c v) →
        let d : PowerTorus D 0 := ⟨_, hd⟩
        let μ := borelHalfModulus (proj D) ⟨d.val, kpPowerCenterPreimage_le_borelPreimage
          (K := K) (n := n) (r := 2) (A := A) D 0 d.property⟩
        ((ωw d : ℂ) * (μ : ℂ))⁻¹ * ρ h₁ = ρ h₂

end Langlands.KazhdanPatterson
