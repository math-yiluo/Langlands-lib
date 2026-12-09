import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness
import Langlands.Representation.NormalizedIntertwining.SpehBlockPermutations

/-! A common convergence chamber for the coarse and refined Speh integrals. -/

namespace Langlands.NormalizedIntertwining

variable {m : ℕ}

theorem segmentParameter_reversed_apply (n k : Fin m → ℕ)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (t : Fin m → ℂ)
    (i : Fin m) (c : Fin (k i + 1)) :
    let S := segmentShape n k
    let S' := permutedShape S w'⁻¹
    let S₂ := permutedShape S' w'
    permutedParameter (B := S₂) (segmentReversal k)
      (permutedParameter (B := S') w' (permutedParameter (B := S) w'⁻¹ (segmentParameter k t)))
      (segmentPosition k ⟨i, c⟩) = (((k i : ℝ) / 2 - (c.rev : ℕ) : ℝ) : ℂ) + t i := by
  intro S S' S₂
  change segmentParameter k t
    ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩)))) = _
  rw [inv_inv, segmentReversal_inv_segmentPosition]
  change segmentParameter k t (w' (w'.symm _)) = _
  rw [Equiv.apply_symm_apply]
  let x := (segmentPosition k).symm (segmentPosition k ⟨i, c.rev⟩)
  change (((k x.1 : ℝ) / 2 - (x.2 : ℕ) : ℝ) : ℂ) + t x.1 = _
  rw [show x = ⟨i, c.rev⟩ from (segmentPosition k).symm_apply_apply ⟨i, c.rev⟩]

/-- Increasing the coarse inversion bound compensates for all differences
of centered segment exponents, uniformly in the coarse parameters. -/
theorem exists_convergenceChamber_segmentBlockPermutation (n k : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (a b : ℝ) :
    let S := segmentShape n k
    let S' := permutedShape S w'⁻¹
    let S₂ := permutedShape S' w'
    let u := fun t => permutedParameter (B := S₂) (segmentReversal k)
      (permutedParameter (B := S') w' (permutedParameter (B := S) w'⁻¹ (segmentParameter k t)))
    ∃ c : ℝ, ∀ t ∈ convergenceChamber σ c,
      t ∈ convergenceChamber σ a ∧ u t ∈ convergenceChamber (segmentBlockPermutation n k σ) b := by
  intro S S' S₂ u
  let K : ℝ := ∑ i, (k i : ℝ)
  have hK (i : Fin m) : (k i : ℝ) ≤ K :=
    Finset.single_le_sum (f := fun i => (k i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  refine ⟨max a (b + 2 * K), fun t ht => ⟨?_, ?_⟩⟩
  · intro ij hij
    exact (le_max_left _ _).trans_lt (ht ij hij)
  · rintro ⟨α, β⟩ hab
    obtain ⟨⟨i, p⟩, rfl⟩ := (segmentPosition k).surjective α
    obtain ⟨⟨j, q⟩, rfl⟩ := (segmentPosition k).surjective β
    have hij := (mem_segmentBlockPermutation_inversions_iff n k σ i j p q).mp hab
    have hgap := (le_max_right a (b + 2 * K)).trans_lt (ht (i, j) hij)
    have hp : (p.rev.val : ℝ) ≤ (k i : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp p.rev.isLt
    have hq : (0 : ℝ) ≤ q.rev.val := Nat.cast_nonneg _
    have hi : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
    have hj : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
    change b < (u t (segmentPosition k ⟨i, p⟩) - u t (segmentPosition k ⟨j, q⟩)).re
    have hu (l : Fin m) (r : Fin (k l + 1)) :
        u t (segmentPosition k ⟨l, r⟩) = (((k l : ℝ) / 2 - (r.rev : ℕ) : ℝ) : ℂ) + t l :=
      segmentParameter_reversed_apply n k w' t l r
    rw [hu, hu]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hgap ⊢
    linarith [hK i, hK j]

end Langlands.NormalizedIntertwining
