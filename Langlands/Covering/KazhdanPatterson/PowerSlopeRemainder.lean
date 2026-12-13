import Langlands.Representation.Jacquet.SlopeFloor

/-! # Bounded remainders for ordered block exponents -/

namespace Langlands.Jacquet

/-- The nonnegative box of residual exponents for `r` blocks at degree `n`. -/
def slopeRemainderBox (n r : ℕ) : Set (Fin r → ℤ) :=
  Set.Icc (fun _ => 0) (fun _ => (r : ℤ) * n)

theorem finite_slopeRemainderBox (n r : ℕ) : (slopeRemainderBox n r).Finite :=
  Set.finite_Icc _ _

private theorem split_gap (n : ℕ) (hn : 0 < n) (k : ℤ) (hk : 0 ≤ k) :
    ∃ t p : ℤ, k = t * n + p ∧ 0 ≤ t ∧ 0 ≤ p ∧ p ≤ n ∧ (p = 0 → t = 0) := by
  by_cases h : k = 0
  · exact ⟨0, 0, by simp [h], le_rfl, le_rfl, by omega, fun _ => rfl⟩
  have hn' : 0 < (n : ℤ) := by omega
  refine ⟨(k - 1) / n, (k - 1) % n + 1, ?_, Int.ediv_nonneg (by omega) hn'.le, ?_⟩
  · rw [mul_comm, ← add_assoc, add_comm _ ((k - 1) % _), Int.emod_add_mul_ediv]
    omega
  · have := Int.emod_nonneg (k - 1) hn'.ne'
    have := Int.emod_lt_of_pos (k - 1) hn'
    omega

/-- Split off a multiple of the covering degree without collapsing positive gaps.
Equal residual exponents force equal quotient exponents. -/
theorem exists_power_slope_remainder (n : ℕ) (hn : 0 < n) {r : ℕ}
    (k : Fin r → ℤ) (hk : Antitone k) :
    ∃ (t p : Fin r → ℤ), p ∈ slopeRemainderBox n r ∧ Antitone t ∧ Antitone p ∧
      (∀ i, k i = t i * n + p i) ∧ (∀ i j, i ≤ j → p i = p j → t i = t j) := by
  induction r with
  | zero =>
    exact ⟨0, 0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun {i} => Fin.elim0 i,
      fun {i} => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    cases r with
    | zero =>
      have hn' : 0 < (n : ℤ) := by omega
      refine ⟨fun _ => k 0 / n, fun _ => k 0 % n, ⟨fun _ => Int.emod_nonneg _ hn'.ne', ?_⟩,
        antitone_const, antitone_const, ?_, fun _ _ _ _ => rfl⟩
      · intro i
        simpa using (Int.emod_lt_of_pos (k 0) hn').le
      · intro i
        rw [show i = 0 by omega, mul_comm, add_comm (G := ℤ)]
        exact (Int.emod_add_mul_ediv _ _).symm
    | succ r =>
      let l (i : Fin (r + 1)) := k i.succ
      obtain ⟨t, p, ⟨hp0, hpN⟩, ht, hp, he, heq⟩ := ih l (fun _ _ h => hk (Fin.succ_le_succ_iff.mpr h))
      obtain ⟨a, b, hab, ha, hb, hbn, hba⟩ := split_gap n hn (k 0 - l 0)
        (sub_nonneg.mpr (hk (Fin.zero_le _)))
      have hbnd (i) : p i ≤ ((r : ℤ) + 1) * n := by simpa using hpN i
      have hp0' (i) : 0 ≤ p i := hp0 i
      refine ⟨Fin.cons (a + t 0) t, Fin.cons (b + p 0) p, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact add_nonneg hb (hp0' 0)
        | succ i => exact hp0' i
      · intro i
        cases i using Fin.cases with
        | zero => simpa [add_mul] using add_le_add hbn (hbnd 0) |>.trans_eq (add_comm _ _)
        | succ i => simpa [add_mul] using (hbnd i).trans (le_add_of_nonneg_right (Int.natCast_nonneg n))
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all only [Fin.cons_zero,
          Fin.cons_succ, Fin.succ_le_succ_iff, le_refl]
        · exact (ht (Fin.zero_le _)).trans (le_add_of_nonneg_left ha)
        · exact ((Fin.succ_pos _).not_ge hij).elim
        · exact ht hij
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all only [Fin.cons_zero,
          Fin.cons_succ, Fin.succ_le_succ_iff, le_refl]
        · exact (hp (Fin.zero_le _)).trans (le_add_of_nonneg_left hb)
        · exact ((Fin.succ_pos _).not_ge hij).elim
        · exact hp hij
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, add_mul]
          have := he 0
          omega
        | succ i => exact he i
      · intro i j hij hpij
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all only [Fin.cons_zero,
          Fin.cons_succ, Fin.succ_le_succ_iff]
        · rename_i j
          have := hp (Fin.zero_le j)
          rw [hba (by omega), zero_add]
          exact heq _ _ (Fin.zero_le j) (by omega)
        · exact ((Fin.succ_pos _).not_ge hij).elim
        · exact heq _ _ hij hpij

end Langlands.Jacquet
