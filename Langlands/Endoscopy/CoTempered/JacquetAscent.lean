import Langlands.Endoscopy.CoTempered.JacquetTransport

/-! # Ascending full derivatives in the co-tempered calculation -/

namespace Langlands.Endoscopy.CoTempered
open JacquetBlocks
universe w v

/-- The derivative at the bottom of a string is nonzero under the first alternative
of Lemma 7.2.3(4), with `S₀` present formally. -/
theorem DerivativeSystem.first_nonzero {W : Type w} {S : DerivativeSystem.{w,v} W}
    (hS : S.Criterion) {σ : S.Rep} {ρ : W} {d : ℕ} (hd : 2 ≤ d) (hmem : (ρ,d) ∈ S.param σ)
    (h : d = 2 ∨ (ρ,d-2) ∈ S.param σ →
      S.cotValue σ ρ d = formalValue (S.cotValue σ) ρ (d-2)) :
    S.deriv ρ d σ ≠ none := by
  intro hzero
  rcases (hS.deriv_eq_none_iff σ ρ d hd hmem).mp hzero with ⟨hg,hm,hne⟩ | ⟨rfl,he⟩
  · have hc := h (.inr hm)
    have he : Even (d-2) ↔ Even d := by simp only [Nat.even_iff]; omega
    have hu : correction (S.param σ) ρ d ≠ 0 := by
      unfold correction
      split <;> simp
    simp only [formalValue, ite_eq_right (show d-2 ≠ 0 by omega), cotValue,
      show correction (S.param σ) ρ (d-2) = correction (S.param σ) ρ d by
        simp only [correction, he]] at hc
    exact hne (mul_left_cancel₀ hu hc)
  · have hc := h (.inl rfl)
    simp [cotValue, correction, formalValue, he] at hc
    norm_num at hc

/-- The consecutive full derivatives at `d,d+2,…,d+2*k`, assuming a nonzero first
derivative at full multiplicity and singleton blocks strictly above `d` up to `d+2*k`.
At `d=2` the source lengths over `ρ` are positive and even, excluding the formal `S₀`. -/
def JacquetAscentStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (S : DerivativeSystem.{w,v} W), S.Criterion →
    ∀ (σ : S.Rep) (ρ : W) (d k : ℕ), 2 ≤ d → (ρ,d) ∈ S.param σ → S.deriv ρ d σ ≠ none →
    (∀ i, 0 < i → i ≤ k → (S.param σ).count (ρ,d+2*i) = 1) →
    (d = 2 → ∀ e, (ρ,e) ∈ S.param σ → 0 < e ∧ Even e) →
    ∃ σ', S.ascend ρ d σ k = some σ' ∧
      S.param σ' = residualA (S.param σ) ρ d (d+2*k) ((S.param σ).count (ρ,d)) ∧
      ∀ c e, (c,e) ∈ S.param σ' →
        S.cotValue σ' c e = shifted (S.cotValue σ) ρ d (d+2*k) c e

end Langlands.Endoscopy.CoTempered
