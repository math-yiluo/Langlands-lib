import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityAdmissibility
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityLie
import Langlands.Shimura.PEL.HarrisKottwitzMatrixSquareIntegrable

/-! # The distinguished matrix multiplicity representation -/

noncomputable section

open Langlands.Archimedean MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)
  (R : HarrisMatrixRealRepresentation.{u,h} n I d) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "J" => harrisMatrixCompactComplement n d
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "M" => multiplicitySpace R.action J τ
local notation "α" => multiplicityAction R.action J τ inc (harrisMatrixCompactComplement_commute n d)

variable (hτ : Continuous τ)
  (hRunitary : ∀ (g : HarrisUnitaryGroup n I d) (x y : R.Space),
    ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ)
  (hτunitary : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ)
  (hτirreducible :
    ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
  (hM : Nontrivial (multiplicitySpace R.action (harrisMatrixCompactComplement n d) τ))

/-- The continuous distinguished-factor action on the nonzero multiplicity space
of an irreducible unitary compact-complement type, with its coordinate Lie action. -/
def harrisMatrixMultiplicityRepresentation : HarrisMatrixRealRepresentation.{0,h} n Unit () where
  Space := M
  action := α
  continuous_action := isContinuousRepresentation_multiplicityAction R.action J τ inc
    (harrisMatrixCompactComplement_commute n d) R.continuous_action
    (continuous_harrisMatrixFactorInclusion n d)
  irreducible := by
    let _ : Nontrivial ↥M := hM
    refine isTopologicallyIrreducible_multiplicityAction R.action J τ inc
      (harrisMatrixCompactComplement_commute n d) (fun c => hRunitary c.val)
      R.irreducible hτunitary hτirreducible ?_
    intro g
    let e := harrisMatrixUnitaryProductEquiv n d
    let p := e.symm g
    exact ⟨p.1, p.2, (e.apply_symm_apply g).symm⟩
  admissible := harrisMatrixMultiplicityAdmissibility_statement n d R τ hτ
  lie := harrisMatrixMultiplicityLie n d R τ
  isGKModule := (harrisMatrixMultiplicityLie_statement n d R τ).1
  differentiates := (harrisMatrixMultiplicityLie_statement n d R τ).2

local notation "R₁" =>
  harrisMatrixMultiplicityRepresentation n d R τ hτ hRunitary hτunitary hτirreducible hM

/-- The full signature-matrix representation and its distinguished multiplicity
realization satisfy equivalent discrete-series tests for Haar measures. -/
def HarrisMatrixMultiplicityRepresentationStatement [Finite I] : Prop :=
  ∀ (ω : Measure U) (μ : Measure U₁) (ν : Measure J),
    ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
    (IsHarrisMatrixDiscreteSeries n I d R.action ω ↔
      IsHarrisMatrixDiscreteSeries n Unit () (R₁).action μ)

theorem harrisMatrixMultiplicityRepresentation_statement [Finite I] :
    HarrisMatrixMultiplicityRepresentationStatement n d R τ hτ hRunitary hτunitary hτirreducible hM :=
  fun ω μ ν hω hμ hν =>
    harrisMatrixMultiplicitySquareIntegrability n d R.action τ ω μ ν hω hμ hν
      R.continuous_action R.irreducible hRunitary hτ hτunitary hτirreducible hM

end Langlands.Shimura.KottwitzReal
