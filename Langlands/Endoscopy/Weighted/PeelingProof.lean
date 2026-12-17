import Langlands.Endoscopy.Weighted.LeviSplitting

namespace Langlands.Endoscopy.Weighted

/-- The comparisons on the whole and removed sets imply the comparison on the retained set. -/
theorem peeling : PeelingStatement := by
  intro Place ι _ _ _ P k₁ k₂ c J S hk₁ hk₂ hc hJ hS hwhole hremove hne L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    -- Transport the second summand to the first kernel, including at the exceptional pair.
    have transport (A B : ι) :
        (k₁ L A B : ℂ) * ((c A : ℂ) * S P.keep A) * J P.remove B =
          (c L : ℂ) * ((k₂ L A B : ℂ) * S P.keep A * S P.remove B) := by
      have hcoeff : (k₁ L A B : ℂ) * c A * c B = (c L : ℂ) * k₂ L A B := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast] using
          congrArg Complex.ofReal (hc L A B)
      rw [hremove B, ← mul_assoc (c L : ℂ), ← mul_assoc (c L : ℂ), ← hcoeff]
      ac_rfl
    have off (A B : ι) (hex : ¬ (A = L ∧ B = ⊥)) :
        (k₁ L A B : ℂ) * J P.keep A * J P.remove B =
          (c L : ℂ) * ((k₂ L A B : ℂ) * S P.keep A * S P.remove B) := by
      by_cases hlt : A < L
      · rw [ih A hlt]
        exact transport A B
      · have hz (k) (hk : IsTriangularSplitting k) : k L A B = 0 := by
          by_contra h
          exact hex ((hk.2 L A B h).resolve_left hlt)
        simp [hz k₁ hk₁, hz k₂ hk₂]
    have hsum := hwhole L
    rw [hJ L, hS L] at hsum
    simp only [Finset.mul_sum] at hsum
    rw [Finset.sum_eq_sum_iff_single (Finset.mem_univ L)
          (fun A _ hA => Finset.sum_congr rfl fun B _ => off A B (fun h => hA h.1)),
        Finset.sum_eq_sum_iff_single (Finset.mem_univ (⊥ : ι))
          (fun B _ hB => off L B (fun h => hB h.2))] at hsum
    have hlast := transport L ⊥
    simp only [hk₁.1, hk₂.1, Complex.ofReal_one, one_mul] at hsum hlast
    exact mul_right_cancel₀ hne (hsum.trans hlast.symm)

end Langlands.Endoscopy.Weighted
