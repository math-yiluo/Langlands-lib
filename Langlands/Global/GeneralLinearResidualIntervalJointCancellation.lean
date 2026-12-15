import Langlands.Global.GeneralLinearResidualIntervalCancellation
import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision

/-! # Simultaneous cancellation across coordinate equalities -/
noncomputable section
open Set Langlands.Analysis.SeveralComplex
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The cleared sum is holomorphic, with transposition signs on equality
hyperplanes. Each equality is listed with just one orientation. -/
def HasPermutationCancellation (Z S : Finset (ι × ι)) (W : Finset (Equiv.Perm ι))
    (term : Equiv.Perm ι → (ι → ℂ) → F) (U : Set (ι → ℂ)) : Prop :=
  (∀ p ∈ Z, p.swap ∉ Z) ∧ (∀ p ∈ Z, ∀ w ∈ W, w * Equiv.swap p.1 p.2 ∈ W) ∧
  (∀ p ∈ Z, ∀ z ∈ U, z p.1 = z p.2 → coordinateDifferenceProduct S 1 z ≠ 0 →
    ∀ w ∈ W, term (w * Equiv.swap p.1 p.2) z = -term w z) ∧
  ∃ H : (ι → ℂ) → F, DifferentiableOn ℂ H U ∧
    ∀ z ∈ U, coordinateDifferenceProduct S 1 z ≠ 0 →
      H z = coordinateDifferenceProduct S 1 z • ∑ w ∈ W, term w z

namespace HasPermutationCancellation
variable {Z S : Finset (ι × ι)} {W : Finset (Equiv.Perm ι)}
    {term : Equiv.Perm ι → (ι → ℂ) → F} {U : Set (ι → ℂ)}

theorem exists_quotient (h : HasPermutationCancellation Z S W term U) (hU : IsOpen U) :
    ∃ D : (ι → ℂ) → F, DifferentiableOn ℂ D U ∧
      ∀ z ∈ U, coordinateDifferenceProduct S 1 z ≠ 0 →
        coordinateDifferenceProduct Z 0 z • D z =
          coordinateDifferenceProduct S 1 z • ∑ w ∈ W, term w z := by
  obtain ⟨hor, hmem, hsign, H, hH, he⟩ := h
  let ℓ (p : ι × ι) : (ι → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.1 -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.2
  have hne (p) (hp : p ∈ Z) : p.1 ≠ p.2 := by
    intro heq
    exact hor p hp ((show p = p.swap from Prod.ext heq heq.symm) ▸ hp)
  have test (p) (hp : p ∈ Z) : ℓ p (Pi.single p.1 1) = 1 := by
    simp [ℓ, (hne p hp).symm]
  have hnz (p) (hp : p ∈ Z) : ℓ p ≠ 0 := by
    intro hzero
    simpa [hzero] using test p hp
  have ht (p) (hp : p ∈ Z) (q) (hq : q ∈ Z) (hpq : p ≠ q) :
      ∃ v, ℓ p v = 1 ∧ ℓ q v = 0 := by
    have hswap : p.swap ≠ q := fun e => hor p hp (e.symm ▸ hq)
    by_cases h₁ : q.1 = p.1 ∨ q.2 = p.1
    · have h₂ : q.1 ≠ p.2 ∧ q.2 ≠ p.2 := by
        rcases h₁ with h₁ | h₁
        · exact ⟨h₁.symm ▸ hne p hp, fun e => hpq (Prod.ext h₁.symm e.symm)⟩
        · exact ⟨fun e => hswap (Prod.ext e.symm h₁.symm), h₁.symm ▸ hne p hp⟩
      refine ⟨-Pi.single p.2 1, ?_, ?_⟩ <;> simp [ℓ, hne p hp, h₂.1, h₂.2]
    · push Not at h₁
      exact ⟨Pi.single p.1 1, test p hp, by simp [ℓ, h₁.1, h₁.2]⟩
  have hz (p) (hp : p ∈ Z) (z) (hzU : z ∈ U) (heq : ℓ p z = 0) : H z = 0 :=
    clearedPermutationSum_eq_zero_of_swap S W term hU hH.continuousOn he
      (hne p hp) (hmem p hp) (hsign p hp) hzU (sub_eq_zero.mp heq)
  obtain ⟨D, hD, hval⟩ := exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes
    Z ℓ (fun _ => 0) hU hH hnz ht hz
  exact ⟨D, hD, fun z hzU hreg => (hval z hzU).trans (he z hzU hreg)⟩

/-- On a slice, `Q` clears the remaining poles and `T` accounts for
extra zeros. It suffices to compare the two products after restriction. -/
theorem exists_restriction (h : HasPermutationCancellation Z S W term U) (hU : IsOpen U)
    {V : Set E} {γ : E → ι → ℂ} (hγ : DifferentiableOn ℂ γ V) (hm : MapsTo γ V U)
    {Q T : E → ℂ} (hT : DifferentiableOn ℂ T V)
    (heq : ∀ s ∈ V, coordinateDifferenceProduct Z 0 (γ s) * Q s =
      coordinateDifferenceProduct S 1 (γ s) * T s) :
    ∃ G : E → F, DifferentiableOn ℂ G V ∧
      ∀ s ∈ V, coordinateDifferenceProduct S 1 (γ s) ≠ 0 →
        G s = Q s • ∑ w ∈ W, term w (γ s) := by
  obtain ⟨D, hD, hval⟩ := h.exists_quotient hU
  refine ⟨fun s => T s • D (γ s), hT.smul (hD.comp hγ hm), fun s hs hreg => ?_⟩
  apply smul_right_injective F hreg
  dsimp only
  rw [← mul_smul, ← heq s hs, mul_comm, mul_smul, hval _ (hm hs) hreg, smul_comm]

end HasPermutationCancellation
end Langlands.Global.GeneralLinearResidual
