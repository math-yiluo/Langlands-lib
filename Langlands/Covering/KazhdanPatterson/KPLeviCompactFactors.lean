import Langlands.Covering.KazhdanPatterson.KPLeviCompactCoefficients

/-! # Compact operators factored with respect to commuting actions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Type} [Group H] {ρ : Representation ℂ H E} {T B C : E →L[ℂ] E}

/-- Factor a bounded operator into an operator in the bicommutant followed
by one in the commutant of a single action. -/
def FactorsForAction (ρ : Representation ℂ H E) (T : E →L[ℂ] E) : Prop :=
  ∃ B C : E →L[ℂ] E, InActionBicommutant ρ B ∧ (∀ g x, C (ρ g x) = ρ g (C x)) ∧ T = C ∘L B

private theorem adjoint_intertwines (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hc : ∀ g x, C (ρ g x) = ρ g (C x)) (g : H) (x : E) :
    C.adjoint (ρ g x) = ρ g (C.adjoint x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨y,rfl⟩ := (show Function.Surjective (ρ g) from
    fun y => ⟨ρ g⁻¹ y, map_map_inv ρ g y⟩) y
  rw [adjoint_inner_right, hc, inner_map_map_of_norm hn, inner_map_map_of_norm hn,
    adjoint_inner_right]

theorem InActionBicommutant.adjoint (hb : InActionBicommutant ρ B)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) : InActionBicommutant ρ B.adjoint := by
  intro A hA x
  have h : B ∘L A.adjoint = A.adjoint ∘L B :=
    ContinuousLinearMap.ext (hb A.adjoint (adjoint_intertwines hn hA))
  have he := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ)) h.symm
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint] at he
  exact DFunLike.congr_fun he x

section
omit [CompleteSpace E]

theorem InActionBicommutant.comp (hb : InActionBicommutant ρ B)
    (hc : InActionBicommutant ρ C) : InActionBicommutant ρ (B ∘L C) := by
  intro A hA x
  rw [comp_apply, hc A hA, hb A hA, comp_apply]

theorem InActionBicommutant.factors (hb : InActionBicommutant ρ B) : FactorsForAction ρ B :=
  ⟨B,ContinuousLinearMap.id ℂ E,hb,fun _ _ => rfl,rfl⟩

theorem FactorsForAction.of_commutes (hc : ∀ g x, C (ρ g x) = ρ g (C x)) :
    FactorsForAction ρ C := ⟨ContinuousLinearMap.id ℂ E,C,fun _ _ _ => rfl,hc,rfl⟩

theorem FactorsForAction.comp (hb : FactorsForAction ρ B) (hc : FactorsForAction ρ C) :
    FactorsForAction ρ (B ∘L C) := by
  obtain ⟨B₁,C₁,hB₁,hC₁,rfl⟩ := hb
  obtain ⟨B₂,C₂,hB₂,hC₂,rfl⟩ := hc
  refine ⟨B₁ ∘L B₂,C₁ ∘L C₂,hB₁.comp hB₂,?_,?_⟩
  · intro g x
    simp only [comp_apply, hC₁, hC₂]
  · ext x
    simp only [comp_apply, hB₁ C₂ hC₂]

end

theorem FactorsForAction.adjoint (h : FactorsForAction ρ T) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    FactorsForAction ρ T.adjoint := by
  obtain ⟨B,C,hb,hc,rfl⟩ := h
  rw [adjoint_comp]
  exact (hb.adjoint hn).factors.comp (.of_commutes (adjoint_intertwines hn hc))

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {π : ∀ i, Representation ℂ (G i) E}

/-- For mutually commuting norm preserving actions, it suffices to find a
nonzero compact operator admitting a factorization for each action separately. -/
theorem HasCompactBlockTest.of_factors (hn : ∀ i g x, ‖π i g x‖ = ‖x‖)
    (hc : ∀ i j, i ≠ j → ∀ g h x, π i g (π j h x) = π j h (π i g x))
    (ht : IsCompactOperator T) (ht0 : T ≠ 0) (hf : ∀ i, FactorsForAction (π i) T) :
    HasCompactBlockTest π := by
  have hh (i) : FactorsForAction (π i) (T.adjoint ∘L T) :=
    ((hf i).adjoint (hn i)).comp (hf i)
  unfold FactorsForAction at hh
  choose B C hb hC he using hh
  refine ⟨T.adjoint ∘L T,B,C,mt adjoint_comp_self_eq_zero_iff.mp ht0,
    ht.continuous_comp T.adjoint.continuous,?_,hb,hC,he,?_⟩
  · intro x y
    change ⟪T.adjoint (T x), y⟫_ℂ = ⟪x, T.adjoint (T y)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  · intro i j x
    by_cases h : i = j
    · subst j; rfl
    refine hb i (B j) ?_ x
    intro g y
    exact hb j (boundedAction (π i) (hn i) g) (fun a z => hc i j h g a z) y

end Langlands.KazhdanPatterson
