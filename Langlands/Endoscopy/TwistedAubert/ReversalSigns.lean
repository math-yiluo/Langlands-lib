import Langlands.Endoscopy.TwistedAubert.GLChain

/-! # Inversions of an involution and the alternating sign on stable cuts -/

open Finset

namespace Langlands.Aubert.Twisted

/-- In a stable set, the larger end of each two-cycle contributes one minus sign. -/
theorem orientationSign_of_involutive {ι : Type*} [LinearOrder ι] (a : Equiv.Perm ι)
    (ha : Function.Involutive a) (s : Finset ι) (hs : s.map a.toEmbedding = s) :
    orientationSign a s = (-1 : ℂ) ^ (s.filter fun j => a j < j).card := by
  have stable {i : ι} (hi : i ∈ s) : a i ∈ s := by
    rw [← hs]
    exact mem_map.mpr ⟨i, hi, rfl⟩
  let I := (s ×ˢ s).filter fun p => p.1 < p.2 ∧ a p.2 < a p.1
  have fixed : (I.filter fun p => a p.2 = p.1).card = (s.filter fun j => a j < j).card := by
    refine card_bij' (fun p _ => p.2) (fun j _ => (a j, j)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨h, he⟩ := mem_filter.mp hp
      obtain ⟨hij, hlt, _⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_product.mp hij).2, he.symm ▸ hlt⟩
    · intro j hj
      obtain ⟨h, hlt⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨stable h, h⟩,
        hlt, by rw [ha j]; exact hlt⟩, rfl⟩
    · intro p hp
      exact Prod.ext (mem_filter.mp hp).2 rfl
  -- On the remaining inversions, (i,j) ↦ (a j,a i) pairs equal signs.
  have cancel : (∏ _p ∈ I.filter (fun p => ¬ a p.2 = p.1), (-1 : ℂ)) = 1 := by
    refine prod_involution (fun p _ => (a p.2, a p.1)) (by simp) ?_ ?_ ?_
    · intro p hp _ he
      exact (mem_filter.mp hp).2 (congrArg Prod.fst he)
    · intro p hp
      obtain ⟨h, hne⟩ := mem_filter.mp hp
      obtain ⟨hij, hlt, hrev⟩ := mem_filter.mp h
      obtain ⟨hi, hj⟩ := mem_product.mp hij
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨stable hj, stable hi⟩,
        hrev, by simpa only [ha p.1, ha p.2] using hlt⟩,
        by simpa only [ha p.1] using Ne.symm hne⟩
    · intro p _
      exact Prod.ext (ha p.1) (ha p.2)
  change (-1 : ℂ) ^ I.card = _
  rw [← prod_const, ← prod_filter_mul_prod_filter_not I (fun p => a p.2 = p.1),
    cancel, mul_one, prod_const, fixed]

end Langlands.Aubert.Twisted

namespace Langlands.Endoscopy.TwistedAubert

open Aubert.Twisted

/-- The degree sign cancels precisely the larger endpoints of the two-cycles. -/
theorem traceWeight_eq_orbit_sign {n : ℕ} (s : Cuts n) (hs : reflect s = s) :
    traceWeight s = (-1 : ℂ) ^ (s.filter fun i => i ≤ roots n i).card := by
  have split := s.card_filter_add_card_filter_not (fun i => i ≤ roots n i)
  simp only [not_le] at split
  rw [traceWeight, orientationSign_of_involutive (roots n) Fin.rev_involutive s hs,
    ← split, pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

/-- Reversal on stable cuts, including the two exchanged cuts of the GL₃ Borel. -/
theorem reversalSigns : ReversalSignsStatement := by
  refine ⟨fun _ => traceWeight_eq_orbit_sign, ?_⟩
  let s : Cuts 3 := univ
  have hs : reflect s = s := map_univ_equiv (roots 3)
  have hcount : (s.filter fun i => i ≤ roots 3 i).card = 1 := by decide +revert
  have hinv : inversionCount (roots 3) s = 1 := by decide +revert
  refine ⟨Equiv.ext (by decide), hs, ?_, ?_⟩
  · change orientationSign (roots 3) s = -1
    rw [orientationSign, hinv, pow_one]
  · rw [traceWeight_eq_orbit_sign s hs, hcount, pow_one]

end Langlands.Endoscopy.TwistedAubert
