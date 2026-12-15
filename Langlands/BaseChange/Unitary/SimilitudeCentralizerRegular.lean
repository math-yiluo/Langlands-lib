import Langlands.MathlibBase

open Module Module.End Polynomial

namespace Langlands.BaseChange.Unitary

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

private theorem separable_of_no_square_zero (f : Module.End K V)
    (h : ∀ n : Module.End K V, Commute f n → n * n = 0 → n = 0) :
    f.charpoly.Separable := by
  classical
  apply (nodup_roots_iff_of_splits f.charpoly_monic.ne_zero (IsAlgClosed.splits _)).mp
  apply Multiset.nodup_iff_count_le_one.mpr
  intro a
  rw [count_roots]
  by_cases ha : f.charpoly.IsRoot a
  · let d := f - a • (1 : Module.End K V)
    have hd : d.ker ≠ ⊥ := by
      unfold d
      rw [← eigenspace_def]
      exact (hasEigenvalue_iff_isRoot_charpoly f a).mpr ha
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show d.range.dualAnnihilator ≠ ⊥ by
        exact fun hbot => hd (LinearMap.ker_eq_bot_iff_range_eq_top.mpr
          (Submodule.dualAnnihilator_eq_bot_iff.mp hbot)))
    have hw' (x : V) : w (d x) = 0 := (Submodule.mem_dualAnnihilator w).mp hw _ ⟨x, rfl⟩
    have aux (x : V) (hx : d x = 0) (h0 : w x = 0) : x = 0 := by
      have hc : Commute d (w.smulRight x) := by
        ext y
        simp [Module.End.mul_apply, hx, hw']
      have hn : w.smulRight x = 0 := by
        apply h
        · simpa [d] using hc.add_left ((Commute.one_left (w.smulRight x)).smul_left a)
        · ext y
          simp [Module.End.mul_apply, h0]
      by_contra hne
      apply hw0
      ext y
      exact (smul_eq_zero.mp (show w y • x = 0 from LinearMap.congr_fun hn y)).resolve_right hne
    have vanish (n : ℕ) (x : V) (hx : (d ^ n) x = 0) (h0 : w x = 0) : x = 0 := by
      induction n generalizing x with
      | zero => simpa using hx
      | succ n ih =>
        apply aux x _ h0
        rw [pow_succ, Module.End.mul_apply] at hx
        exact ih (d x) hx (hw' x)
    have hi : Function.Injective (w.domRestrict (f.maxGenEigenspace a)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      obtain ⟨n, hn⟩ := (mem_maxGenEigenspace f a x.val).mp x.property
      exact Subtype.ext (vanish n x.val hn hx)
    rw [← LinearMap.finrank_maxGenEigenspace_eq]
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  · simp [rootMultiplicity_eq_zero ha]

/-- The commutant of `A` has no nonzero square-zero element. -/
def SimilitudeReducedCommutant {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι k) : Prop :=
  ∀ N : Matrix ι ι k, Commute A N → N * N = 0 → N = 0

/-- Over an algebraically closed field a matrix with no nonzero square-zero
matrix in its commutant has distinct eigenvalues. -/
theorem similitude_charpoly_separable_of_no_square_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (h : SimilitudeReducedCommutant A) :
    A.charpoly.Separable := by
  let e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  rw [← Matrix.charpoly_toLin']
  apply separable_of_no_square_zero (e A)
  intro n hc hn
  apply e.symm.injective
  rw [map_zero]
  exact h _ (by simpa using hc.map e.symm) (by rw [← map_mul, hn, map_zero])

end Langlands.BaseChange.Unitary
