import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof

/-! # Reordering a decreasing discrete-series induction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two weakly decreasing orders of the same fine datum give bijectively
intertwined inductions. -/
def DecreasingDiscreteInductionReorderFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ)
    (u v : Equiv.Perm (Fin B.length)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    Antitone (fun i => (s (u i)).re) → Antitone (fun i => (s (v i)).re) →
    ∃ T : InducedMap (permutedBlocks u⁻¹ π) (permutedParameter u⁻¹ s)
        (permutedBlocks v⁻¹ π) (permutedParameter v⁻¹ s),
      Function.Bijective T.1

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem regular_of_antitone
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1))) (a : Fˣ)
    {N : ℕ} {B : BlockShape N} (π : Blocks F B) (s : Fin B.length → ℂ)
    (ρ : Equiv.Perm (Fin B.length))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (hs : Antitone (fun i => (s i).re)) :
    IsNormalizedHolomorphicAt S a ρ π s := by
  apply hH a N B π hπ ρ s
  intro p hp
  change -1 < (s p.1 - s p.2).re
  rw [Complex.sub_re]
  have h := hs ((mem_permutationInversions_iff _ _ _).mp hp).1.le
  linarith

set_option maxHeartbeats 1500000 in
private theorem decreasingDiscreteInductionReorderFor
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hC : NormalizedCocycleFor F S) : DecreasingDiscreteInductionReorderFor F S := by
  intro N B π s u v hπ hu hv
  let a : Fˣ := 1
  let ρ := v⁻¹ * u
  let B₀ := permutedShape B u⁻¹
  let π₀ := permutedBlocks u⁻¹ π
  let s₀ := permutedParameter u⁻¹ s
  let π₁ := permutedBlocks (B := B₀) ρ π₀
  let s₁ := permutedParameter (B := B₀) ρ s₀
  have hm : ρ * u⁻¹ = v⁻¹ := by simp [ρ, mul_assoc]
  have hπ₀ : ∀ i, (π₀ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π₀ i) t :=
    fun i => hπ ((u⁻¹)⁻¹ i)
  have hs₀ : Antitone (fun i => (s₀ i).re) := by
    change Antitone (fun i : Fin B.length => (s ((u⁻¹)⁻¹ i)).re)
    rwa [inv_inv]
  have hs₁ : Antitone (fun i => (s₁ i).re) := by
    change Antitone (fun i => (permutedParameter (ρ * u⁻¹) s i).re)
    rw [hm]
    change Antitone (fun i : Fin B.length => (s ((v⁻¹)⁻¹ i)).re)
    rwa [inv_inv]
  obtain ⟨P, hP, hPs⟩ := regular_of_antitone hH a π₀ s₀ ρ hπ₀ hs₀
  have hV : IsNormalizedValue S a (B := B₀) ρ π₀ s₀ (P.value s₀) := ⟨P, hP, hPs, rfl⟩
  have hQ := regular_of_antitone hH a π₁ s₁ ρ⁻¹ (fun i => hπ₀ (ρ⁻¹ i)) hs₁
  have hR := regular_of_antitone hH a
    (permutedBlocks (B := permutedShape B₀ ρ) ρ⁻¹ π₁) (permutedParameter ρ⁻¹ s₁) ρ⁻¹⁻¹
    (fun i => hπ₀ (ρ⁻¹ (ρ⁻¹⁻¹ i))) (by
      change Antitone (fun i => (permutedParameter (ρ⁻¹ * ρ) s₀ i).re)
      rw [inv_mul_cancel]
      exact hs₀)
  have hbij := normalizedValue_bijective_of_inverse hC (fun i => (hπ₀ i).1) hV hQ hR
  have hmap : ∃ T : InducedMap π₀ s₀ (permutedBlocks (ρ * u⁻¹) π)
        (permutedParameter (ρ * u⁻¹) s), Function.Bijective T.1 :=
    ⟨P.value s₀, hbij⟩
  rwa [hm] at hmap

/-- Reordering within ties in a weakly decreasing discrete-series induction
gives an isomorphism over either archimedean field. -/
def DecreasingDiscreteInductionReorderStatement : Prop :=
  DecreasingDiscreteInductionReorderFor ℝ realParameterSystem ∧
    DecreasingDiscreteInductionReorderFor ℂ complexParameterSystem

theorem decreasingDiscreteInductionReorder : DecreasingDiscreteInductionReorderStatement :=
  ⟨decreasingDiscreteInductionReorderFor realDiscreteInversionHolomorphy normalizedCocycle.1,
    decreasingDiscreteInductionReorderFor discreteSeriesInversionHalfPlane.1 normalizedCocycle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
