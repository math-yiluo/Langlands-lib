import Langlands.Endoscopy.Real.RealOddBlocksStatement

/-! # Counting lines and planes in an orthogonal real Weil parameter -/

namespace Langlands.Endoscopy.Real

open Weil.Archimedean RealWeil Finset

universe u

/-- A multiplicity-free orthogonal sum in dimension `2 * (m + 1)` consists of
`m + 1` planes or of the two distinct orthogonal lines and `m` planes. -/
theorem realOddBlocks : RealOddBlocksStatement.{u} := by
  classical
  intro m ρ ι _ D
  have plane (i : ι) (hi : ¬ Odd (D.dim i)) : D.dim i = 2 := by
    have hle : D.dim i ≤ 2 := by
      simpa using irreducible_finrank_le_two (columnRep (D.block i)) (D.irreducible i)
    have hpos := D.pos i
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hi
    omega
  have sum_planes (s : Finset ι) (hs : ∀ i ∈ s, D.dim i = 2) :
      ∑ i ∈ s, D.dim i = s.card * 2 := by
    calc
      _ = ∑ _i ∈ s, 2 := sum_congr rfl hs
      _ = _ := by simp
  have line (i : ι) (hi : Odd (D.dim i)) :=
    isRealLine_of_odd (D.block i) (D.irreducible i) (D.parity i) hi
  have unique {i k : ι} {a : ℂ} (hne : i ≠ k)
      (hi : IsRealLine (D.block i) a) (hk : IsRealLine (D.block k) a) : False :=
    (hi.equiv hk).elim (D.distinct i k hne).false
  have hdim := D.real_dimension
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    -- A single line and any number of planes would have odd total dimension.
    obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ Odd (D.dim k) := by
      by_contra h
      have hs := sum_planes (univ.erase i) fun l hl =>
        plane l fun ho => h ⟨l, (mem_erase.mp hl).1, ho⟩
      rw [← add_sum_erase _ D.dim (mem_univ i), hs] at hdim
      obtain ⟨t, ht⟩ := hi
      omega
    -- Order the two lines by their signs.
    obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, p ≠ q ∧ IsRealLine (D.block p) 1 ∧
        IsRealLine (D.block q) (-1) := by
      rcases line i hi with pi | ni <;> rcases line k hk with pk | nk
      · exact (unique hki pk pi).elim
      · exact ⟨i, k, hki.symm, pi, nk⟩
      · exact ⟨k, i, hki, pk, ni⟩
      · exact (unique hki nk ni).elim
    have rest (l : ι) (hlp : l ≠ p) (hlq : l ≠ q) : D.dim l = 2 := by
      apply plane
      intro ho
      rcases line l ho with h | h
      · exact unique hlp h hp
      · exact unique hlq h hq
    refine ⟨p, q, hpq, hp, hq, rest, ?_⟩
    have hqmem : q ∈ univ.erase p := mem_erase.mpr ⟨hpq.symm, mem_univ q⟩
    have hs := sum_planes ((univ.erase p).erase q) fun l hl =>
      rest l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
    rw [← add_sum_erase _ D.dim (mem_univ p), ← add_sum_erase _ D.dim hqmem,
      hp.1, hq.1, hs] at hdim
    rw [← card_univ, ← card_erase_add_one (mem_univ p), ← card_erase_add_one hqmem]
    omega
  · rintro ⟨i, _, _, hi, _⟩
    exact ⟨i, hi.1.symm ▸ odd_one⟩
  · intro h
    have hall (i : ι) := plane i fun hi => h ⟨i, hi⟩
    refine ⟨hall, ?_⟩
    rw [sum_planes univ (fun i _ => hall i), card_univ] at hdim
    omega
  · rintro ⟨hall, _⟩ ⟨i, hi⟩
    rw [hall i] at hi
    exact (Nat.not_odd_iff_even.mpr even_two) hi

end Langlands.Endoscopy.Real
