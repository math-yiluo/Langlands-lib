import Langlands.Stabilization.Conventions.PrimeBounds
import Langlands.Endoscopy.Weighted.UniformFiniteExceptionProof
import Langlands.LocalField.Normalization.Proof

/-! # Comparison of the prime bounds in global stabilization -/

namespace Langlands.Stabilization.Conventions

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Endoscopy.Weighted

universe u

private theorem totient_bounded (r : ℕ) : BddAbove {m : ℕ | 0 < m ∧ m.totient ≤ r} := by
  refine ⟨r * ∏ p ∈ Finset.Icc 1 (r+1), p, ?_⟩
  rintro m ⟨hm, hr⟩
  have hsub : m.primeFactors ⊆ Finset.Icc 1 (r+1) := by
    intro p hp
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr hm)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.totient_prime hprime] at h
    exact Finset.mem_Icc.mpr ⟨hprime.pos, by omega⟩
  calc
    m ≤ m * ∏ p ∈ m.primeFactors, (p - 1) := Nat.le_mul_of_pos_right _ (Finset.prod_pos
      fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
    _ = m.totient * ∏ p ∈ m.primeFactors, p := (Nat.totient_mul_prod_primeFactors m).symm
    _ ≤ _ := Nat.mul_le_mul hr (Finset.prod_le_prod_of_subset_of_one_le hsub
      fun _ hp _ => (Finset.mem_Icc.mp hp).1)

theorem waldspurgerPsi_zero : waldspurgerPsi 0 = 0 := by
  have he : {m : ℕ | 0 < m ∧ m.totient ≤ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => (Nat.totient_pos.mpr h.1).not_ge h.2
  rw [waldspurgerPsi, he]
  simp

theorem waldspurgerPsi_greatest (r : ℕ) (hr : 0 < r) :
    IsGreatest {m : ℕ | 0 < m ∧ m.totient ≤ r} (waldspurgerPsi r) :=
  ⟨Nat.sSup_mem ⟨1, Nat.one_pos, by rw [Nat.totient_one]; omega⟩ (totient_bounded r),
    fun _ h => le_csSup (totient_bounded r) h⟩

variable {k : Type u} [Field k] [NumberField k]

theorem mwLargePrime_iff (r d : ℕ) (v : FinitePlace k) :
    mwLargePrime r d v ↔ 5 < residuePrime v ∧ d * completionDegree v + 1 < residuePrime v ∧
      ∀ m : ℕ, 0 < m → m.totient ≤ r → m * completionDegree v + 1 < residuePrime v := by
  unfold mwLargePrime waldspurgerN
  have mono : Monotone fun n : ℕ => n * completionDegree v + 1 :=
    fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  refine and_congr_right fun _ => ⟨fun h => ⟨lt_of_le_of_lt (mono (le_max_right _ _)) h,
    fun m hm ht => lt_of_le_of_lt (mono (le_max_of_le_left (le_csSup (totient_bounded r)
      (show m ∈ {n : ℕ | 0 < n ∧ n.totient ≤ r} from ⟨hm, ht⟩)))) h⟩, ?_⟩
  rintro ⟨hd, h⟩
  rcases le_total (waldspurgerPsi r) d with hle | hle
  · rwa [max_eq_right hle]
  rw [max_eq_left hle]
  by_cases hr : r = 0
  · subst r
    exact lt_of_le_of_lt (mono (by rw [waldspurgerPsi_zero]; exact Nat.zero_le _)) hd
  exact h _ (waldspurgerPsi_greatest r (Nat.pos_of_ne_zero hr)).1.1
    (waldspurgerPsi_greatest r (Nat.pos_of_ne_zero hr)).1.2

theorem mwNumericalExceptions_finite (k : Type u) [Field k] [NumberField k]
    (r d : ℕ) (B : Finset ℚ) (hB : 0 ∉ B) : (mwNumericalExceptions k r d B).Finite := by
  obtain ⟨V, _, _, hV⟩ := uniformFiniteException k ∅ {waldspurgerN r d} B 0 hB
  refine V.finite_toSet.subset fun v hv => ?_
  by_contra hn
  obtain ⟨_, h5, hd, hu⟩ := hV v hn
  rcases hv with h | ⟨b, hb, hn⟩
  · exact h ⟨h5, hd _ (Finset.mem_singleton_self _)⟩
  · exact hn (hu b hb)

theorem primeBounds : PrimeBoundsStatement.{u} := by
  refine ⟨⟨waldspurgerPsi_zero, waldspurgerPsi_greatest⟩, ?_⟩
  intro k _ _ r d
  constructor
  · intro v
    have he : (topologicalData v).ramificationIndex * (topologicalData v).residueDegree =
        completionDegree v := (topologicalData v).ramificationIndex_mul_residueDegree
    refine ⟨mwLargePrime_iff r d v, fun h => ?_, ?_⟩
    · have hle : (topologicalData v).ramificationIndex ≤ completionDegree v :=
        he ▸ Nat.le_mul_of_pos_right _ (topologicalData v).residueDegree_pos
      exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) h.2
    · rw [mul_assoc, he, ← not_lt, max_lt_iff]
      rfl
  · intro S B hB
    refine ⟨⟨S.finite_toSet.union (mwNumericalExceptions_finite k r d B hB),
      Set.subset_union_left, fun v hv => ?_⟩, ?_⟩
    · exact ⟨by_contra fun h => hv (.inr (.inl h)),
        fun b hb => by_contra fun h => hv (.inr (.inr ⟨b, hb, h⟩))⟩
    · rintro V ⟨_, hS, hV⟩ v (hs | h)
      · exact hS hs
      by_contra hv
      rcases h with h | ⟨b, hb, h⟩
      · exact h (hV v hv).1
      · exact h ((hV v hv).2 b hb)

end Langlands.Stabilization.Conventions
