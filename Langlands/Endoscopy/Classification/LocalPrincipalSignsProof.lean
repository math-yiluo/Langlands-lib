import Langlands.Endoscopy.Classification.LocalPrincipalSigns

/-! # The signed sum over principal Weyl labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open TwistedAubert
open scoped Classical
universe u

namespace Sign

variable {N : ℕ} {Q : Type u} {G : Index Q}

private def short (s : Cuts N) : Cuts N := s.filter fun j => j ≠ roots N j

private theorem short_no_middle (s : Cuts N) : ¬middle (short s) := by
  rintro ⟨j, hj, he⟩
  exact (Finset.mem_filter.mp hj).2 he

private theorem short_stable (s : Cuts N) (h : reflect s = s) :
    reflect (short s) = short s := by
  ext j
  rw [short, Finset.mem_filter]
  conv_rhs => rw [← h]
  simp only [reflect, Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, ⟨hi, hn⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, fun he => hn ((roots N).injective he)⟩
  · rintro ⟨⟨i, hi, rfl⟩, hn⟩
    exact ⟨i, ⟨hi, fun he => hn (congrArg (roots N) he)⟩, rfl⟩

private theorem standard_project (s : Cuts G.degree) (hs : reflect s = s)
    (b : Bool) (hb : b ∈ weyl G s) : project G s b ∈ standard G := by
  rw [standard, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases hm : merged G s
  · rw [project, ite_eq_left hm]
    refine ⟨short_stable s hs, ?_, fun h => short_no_middle s h.2⟩
    change false ∈ weyl G (short s)
    simp [weyl, short_no_middle]
  · rw [project, ite_eq_right hm]
    exact ⟨hs, hb, fun h => hm h.1⟩

private def contribution (G : Index Q) (F : Label G → ℂ) (s : Cuts G.degree) : ℂ :=
  if merged G s ∧ middle s then 0
  else ∑ b ∈ weyl G s, (-1 : ℂ) ^ splitRank G (s, b) * F (s, b)

private theorem standard_sum (G : Index Q) (F : Label G → ℂ) :
    (∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * F q) =
    ∑ s : Cuts G.degree with reflect s = s, contribution G F s := by
  rw [standard, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : reflect s = s
  · by_cases hm : merged G s ∧ middle s
    · simp [hs, hm, contribution]
    · simp only [hs, true_and, hm, not_false_eq_true, and_true, ite_true, contribution, ite_false]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · simp [hs]

private theorem weyl_both (s : Cuts G.degree) (hm : merged G s) (hj : middle s) :
    weyl G s = Finset.univ := by
  obtain ⟨n, rfl⟩ := hm.1
  unfold Index.splitEven at *
  simp only [weyl, hj, ite_true]

private theorem difference (G : Index Q) (F : Label G → ℂ) (s : Cuts G.degree) :
    (-1 : ℂ) ^ rank s * (∑ b ∈ weyl G s, F (project G s b)) - contribution G F s =
      if merged G s then 2 * (-1 : ℂ) ^ rank s * F (short s, false) else 0 := by
  by_cases hm : merged G s
  · by_cases hj : middle s
    · simp [contribution, hm, hj, weyl_both s hm hj, project, short]
      ring
    · have he : (s.filter fun j => j ≠ roots G.degree j) = s :=
        Finset.filter_true_of_mem fun j h he => hj ⟨j, h, he⟩
      simp [contribution, hm, hj, weyl, project, splitRank, short, he, pow_succ]
      ring
  · simp [contribution, hm, project, splitRank, Finset.mul_sum]

private theorem exists_fixed (s : Cuts G.degree) (h : merged G s) :
    ∃ j : Fin (G.degree - 1), roots G.degree j = j := by
  obtain ⟨n, rfl⟩ := h.1
  let j : Fin (2 * (n + 1) - 1) := ⟨n, by omega⟩
  refine ⟨j, Fin.ext ?_⟩
  change (Fin.rev j).val = n
  simp only [Fin.rev, j]
  omega

private def toggle (j : Fin (N - 1)) (s : Cuts N) : Cuts N :=
  if j ∈ s then s.erase j else insert j s

private theorem toggle_twice (j : Fin (N - 1)) (s : Cuts N) :
    toggle j (toggle j s) = s := by
  by_cases h : j ∈ s
  · simp [toggle, h]
  · simp [toggle, h]

private theorem toggle_ne (j : Fin (N - 1)) (s : Cuts N) : toggle j s ≠ s := by
  intro he
  have h : j ∈ toggle j s ↔ j ∉ s := by by_cases hj : j ∈ s <;> simp [toggle, hj]
  rw [he] at h
  exact iff_not_self h

private theorem toggle_stable {j : Fin (N - 1)} (hj : roots N j = j)
    (s : Cuts N) (hs : reflect s = s) : reflect (toggle j s) = toggle j s := by
  unfold reflect at *
  by_cases h : j ∈ s
  · simp only [toggle, h, ite_true, Finset.map_erase, Equiv.toEmbedding_apply, hj, hs]
  · simp only [toggle, h, ite_false, Finset.map_insert, Equiv.toEmbedding_apply, hj, hs]

private theorem toggle_merged {j : Fin (G.degree - 1)} (hj : roots G.degree j = j)
    (s : Cuts G.degree) (h : merged G s) : merged G (toggle j s) := by
  refine ⟨h.1, h.2.imp_right ?_⟩
  rintro ⟨k, hk, he⟩
  have hn : k ≠ j := by
    rintro rfl
    rw [hj] at he
    omega
  refine ⟨k, ?_, he⟩
  by_cases hm : j ∈ s <;> simp [toggle, hm, hn, hk]

private theorem short_toggle {j : Fin (N - 1)} (hj : roots N j = j) (s : Cuts N) :
    short (toggle j s) = short s := by
  ext k
  by_cases he : k = j
  · simp [short, he, hj]
  · by_cases hm : j ∈ s <;> simp [short, toggle, hm, he]

private theorem sign_toggle {j : Fin (N - 1)} (hj : roots N j = j) (s : Cuts N) :
    (-1 : ℂ) ^ rank (toggle j s) = -((-1 : ℂ) ^ rank s) := by
  have add (a : Cuts N) (ha : j ∉ a) : rank (insert j a) = rank a + 1 := by
    unfold rank
    rw [Finset.filter_insert, ite_eq_left hj.ge, Finset.card_insert_of_notMem]
    exact fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : j ∈ s
  · have he := add (s.erase j) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h] at he
    rw [toggle, ite_eq_left h, he, pow_succ]
    ring
  · rw [toggle, ite_eq_right h, add s h, pow_succ]
    ring

private theorem cancel (G : Index Q) (F : Label G → ℂ) :
    (∑ s : Cuts G.degree with reflect s = s,
      if merged G s then 2 * (-1 : ℂ) ^ rank s * F (short s, false) else 0) = 0 := by
  rw [← Finset.sum_filter]
  by_cases h : ∃ j : Fin (G.degree - 1), roots G.degree j = j
  · obtain ⟨j, hj⟩ := h
    refine Finset.sum_involution (fun s _ => toggle j s) (fun s _ => ?_)
      (fun s _ _ => toggle_ne j s) (fun s hs => ?_) (fun s _ => toggle_twice j s)
    · rw [short_toggle hj, sign_toggle hj]
      ring
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨toggle_stable hj _ hs.1, toggle_merged hj _ hs.2⟩
  · exact Finset.sum_eq_zero fun s hs => (h (exists_fixed s (Finset.mem_filter.mp hs).2)).elim

end Sign

theorem signs : SignStatement.{u} := by
  intro Q G
  refine ⟨fun s hs b hb => Sign.standard_project s hs b hb, fun F => ?_⟩
  rw [Sign.standard_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl (fun s _ => Sign.difference G F s)).trans (Sign.cancel G F)

end Langlands.Endoscopy.Classification.PrincipalCuts
