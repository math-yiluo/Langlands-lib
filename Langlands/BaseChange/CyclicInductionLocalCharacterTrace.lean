import Langlands.BaseChange.KappaLift
import Langlands.Group.GL.LocalFieldTopology

/-! # Character comparison on localized matched tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.HarmonicAnalysis MeasureTheory Set

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u v uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] {m d : ℕ}

local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E

/-- Localized matching tests with the discriminant ratio in their integrals
give the elliptic character comparison from the distribution identity. -/
theorem IsKappaLift.ellipticCharacter_of_localTests
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle} {σ : E ≃ₐ[F] E} {e₀ : E}
    {τ : Representation ℂ H W} {hτ : IsAdmissible τ}
    {π : Representation ℂ G V} {hπ : IsAdmissible π}
    {A : Module.End ℂ V} {c : ℂ} (hLift : IsKappaLift b κ σ e₀ τ hτ π hπ A c)
    {γ : H} {Θ : ℂ} {χ : Fin d → ℂ}
    (hΘ : HasTwistedCharacterValue π hπ A (restrictionEmbedding b m γ) Θ)
    (hχ : ∀ i : Fin d, HasCharacterValue τ hτ (entrywiseAut (σ ^ (i : ℕ)) m γ) (χ i))
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (hTests :
      ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
        (U : Set G) (U' : Fin d → Set H), IsOpen U → restrictionEmbedding b m γ ∈ U →
        (∀ i, IsOpen (U' i)) → (∀ i, entrywiseAut (σ ^ (i : ℕ)) m γ ∈ U' i) →
        ∃ (φ : SchwartzBruhat G) (f : Fin d → SchwartzBruhat H) (a : ℂ),
          IsRegularSupported φ ∧
          (∀ h : H, (∑ i, f i : SchwartzBruhat H) h ≠ 0 →
            IsRegularSemisimple (restrictionEmbedding b m h)) ∧
          AreKappaMatching b κ σ e₀ μG μH φ (∑ i, f i : SchwartzBruhat H) ∧
          Function.support (φ : G → ℂ) ⊆ U ∧
          (∀ i, Function.support (f i : H → ℂ) ⊆ U' i) ∧
          a ≠ 0 ∧ (∫ x, φ x ∂μG) = a ∧
          ∀ i, (∫ x, f i x ∂μH) * star (inductionTransferFactor b κ σ e₀ γ) = a) :
    inductionTransferFactor b κ σ e₀ γ * star Θ = star c * ∑ i, star (χ i) := by
  classical
  obtain rfl : ‹MeasurableSpace G› = borel G := BorelSpace.measurable_eq
  obtain rfl : ‹MeasurableSpace H› = borel H := BorelSpace.measurable_eq
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let μG : Measure G := Measure.haar
  let μH : Measure H := Measure.haar
  obtain ⟨U, hUo, hUγ, hVal⟩ := hΘ μG
  choose U' hU'o hU'γ hVal' using fun i => hχ i μH
  obtain ⟨φ, f, a, hReg, hReg', hMatch, hφ, hf, ha, hVol, hVol'⟩ :=
    hTests μG μH U U' hUo hUγ hU'o hU'γ
  have hSum :
      Character.distribution μH τ hτ (∑ i, f i) = ∑ i, χ i * ∫ x, f i x ∂μH := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hVal' i (f i) (hf i)
  have hTrace := hLift.2.2 μG μH φ (∑ i, f i) hReg hReg' hMatch
  rw [hVal φ hφ, hVol, hSum] at hTrace
  let Δ := inductionTransferFactor b κ σ e₀ γ
  have heq : Θ * star Δ = c * ∑ i, χ i := by
    apply mul_right_cancel₀ ha
    calc
      _ = (Θ * a) * star Δ := by ring
      _ = (c * ∑ i, χ i * ∫ x, f i x ∂μH) * star Δ := by rw [hTrace]
      _ = c * ∑ i, χ i * a := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hVol' i]
      _ = _ := by rw [mul_assoc, Finset.sum_mul]
  simpa only [Δ, star_mul, star_star, star_sum, mul_comm] using congrArg (star : ℂ → ℂ) heq

end Langlands.BaseChange
