import Langlands.AbelianVariety.FiniteField.CMTypeCountsStatement

/-! # Choosing a CM type with prescribed local counts -/

open Langlands.Shimura Langlands.Global NumberField IsDedekindDomain

namespace Langlands.AbelianVariety

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
    (p : ℕ) [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

/-- The selected embeddings at the conjugate prime correspond exactly to the
unselected embeddings at the original prime. -/
theorem cmTypeCounts_add_conjugate (Φ : CMType L) (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = w} +
      Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = conjPrime w} =
    Nat.card {σ : L →+* ℂ // harrisPrime p θ σ = w} := by
  classical
  let H := {σ : L →+* ℂ // harrisPrime p θ σ = w}
  let P : H → Prop := fun σ => σ.val ∈ Φ
  let e : {σ : H // P σ} ≃ {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = w} :=
    { toFun := fun σ => ⟨σ.val.val, σ.property, σ.val.property⟩
      invFun := fun σ => ⟨⟨σ.val, σ.property.2⟩, σ.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : {σ : H // ¬ P σ} ≃ {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = conjPrime w} :=
    { toFun := fun σ => ⟨ComplexEmbedding.conjugate σ.val.val,
        (Φ.mem_conjugate_iff _).mpr σ.property, by rw [harrisPrime_conjugate, σ.val.property]⟩
      invFun := fun σ => ⟨⟨ComplexEmbedding.conjugate σ.val,
        by rw [harrisPrime_conjugate, σ.property.2, conjPrime_conjPrime]⟩,
        fun h => (Φ.mem_conjugate_iff _).mp h σ.property.1⟩
      left_inv := fun σ => Subtype.ext (Subtype.ext (ComplexEmbedding.involutive_conjugate L _))
      right_inv := fun σ => Subtype.ext (ComplexEmbedding.involutive_conjugate L _) }
  rw [← Nat.card_congr e, ← Nat.card_congr e', ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P)

/-- Choose subsets on the smaller primes of two-element conjugate pairs and
use a canonical CM type on fibres over fixed primes. -/
private theorem cmType_choose [LinearOrder (HeightOneSpectrum (𝓞 L))]
    (S : HeightOneSpectrum (𝓞 L) → Set (L →+* ℂ)) :
    ∃ Φ : CMType L, ∀ σ : L →+* ℂ,
      harrisPrime p θ σ < conjPrime (harrisPrime p θ σ) →
        (σ ∈ Φ ↔ σ ∈ S (harrisPrime p θ σ)) := by
  classical
  let P : (L →+* ℂ) → Prop := fun σ =>
    let w := harrisPrime p θ σ
    if w < conjPrime w then σ ∈ S w
    else if conjPrime w < w then ComplexEmbedding.conjugate σ ∉ S (conjPrime w)
    else σ ∈ CMType.canonical L
  have hP : ∀ σ : L →+* ℂ, P (ComplexEmbedding.conjugate σ) ↔ ¬ P σ := by
    intro σ
    simp only [P, harrisPrime_conjugate, conjPrime_conjPrime,
      ComplexEmbedding.involutive_conjugate L σ]
    rcases lt_trichotomy (harrisPrime p θ σ) (conjPrime (harrisPrime p θ σ)) with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h.symm]
    · simp [h, not_lt_of_ge h.le]
  exact ⟨⟨{σ | P σ}, hP⟩, fun σ h => by change P σ ↔ _; simp [P, h]⟩

/-- Realize complementary embedding counts by a single CM type. -/
theorem cmTypeCounts : CMTypeCountsStatement := by
  classical
  intro L _ _ _ p _ θ n hn
  let : LinearOrder (HeightOneSpectrum (𝓞 L)) := linearOrderOfSTO WellOrderingRel
  let H := fun w : HeightOneSpectrum (𝓞 L) => {σ : L →+* ℂ | harrisPrime p θ σ = w}
  have hS : ∀ w, ∃ S : Set (L →+* ℂ), S ⊆ H w ∧
      ((p : 𝓞 L) ∈ w.asIdeal → S.ncard = n w) := by
    intro w
    by_cases hw : (p : 𝓞 L) ∈ w.asIdeal
    · have hle : n w ≤ (H w).ncard := by
        rw [← Nat.card_coe_set_eq]
        exact (Nat.le_add_right _ _).trans_eq (hn w hw)
      obtain ⟨S, hsub, hc⟩ := Set.exists_subset_card_eq hle
      exact ⟨S, hsub, fun _ => hc⟩
    · exact ⟨∅, Set.empty_subset _, fun h => (hw h).elim⟩
  choose S hsub hc using hS
  obtain ⟨Φ, hΦ⟩ := cmType_choose p θ S
  let count := fun w : HeightOneSpectrum (𝓞 L) =>
    Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = w}
  have small : ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      w < conjPrime w → count w = n w := by
    intro w hw hlt
    have heq : {σ : L →+* ℂ | σ ∈ Φ ∧ harrisPrime p θ σ = w} = S w := by
      ext σ
      have hm (he : harrisPrime p θ σ = w) : σ ∈ Φ ↔ σ ∈ S w := by
        simpa only [he] using hΦ σ (by rwa [he])
      exact ⟨fun h => (hm h.2).mp h.1, fun h => ⟨(hm (hsub w h)).mpr h, hsub w h⟩⟩
    change Nat.card ↥{σ : L →+* ℂ | σ ∈ Φ ∧ harrisPrime p θ σ = w} = n w
    rw [heq, Nat.card_coe_set_eq, hc w hw]
  refine ⟨Φ, fun w hw => ?_⟩
  change count w = n w
  have hsum : count w + count (conjPrime w) = n w + n (conjPrime w) :=
    (cmTypeCounts_add_conjugate p θ Φ w).trans (hn w hw).symm
  rcases lt_trichotomy w (conjPrime w) with h | h | h
  · exact small w hw h
  · rw [← h] at hsum
    omega
  · have hw' : (p : 𝓞 L) ∈ (conjPrime w).asIdeal := by
      simpa only [conjPrime_asIdeal, Ideal.mem_comap, RingHom.coe_coe, map_natCast] using hw
    rw [small (conjPrime w) hw' (by rwa [conjPrime_conjPrime])] at hsum
    exact Nat.add_right_cancel hsum

end Langlands.AbelianVariety
