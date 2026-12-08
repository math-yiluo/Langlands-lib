import Langlands.Analysis.SeveralComplex.EntireHyperplaneCancellation
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry
import Mathlib.Topology.Baire.Lemmas

/-!
# Inversion factors on the reversed segment parameter

When a permutation preserves the order within each segment, its
inversion differences on the reversed segment parameter are nonconstant
affine functions of the segment centers.
-/

noncomputable section

open Langlands.GeneralLinear Langlands.Analysis.SeveralComplex
open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Archimedean

variable {m : ℕ} (k : Fin m → ℕ)

/-- The parameter of a list of segments after reversing the order of the
blocks within each segment. -/
def reversedSegmentParameter (t : Fin m → ℂ) (j : Fin (∑ i, (k i + 1))) : ℂ :=
  segmentParameter k t ((segmentReversal k).symm j)

theorem differentiable_segmentParameter_reindex {κ : Type} (r : κ → Fin (∑ i, (k i + 1))) :
    Differentiable ℂ (fun (t : Fin m → ℂ) j => segmentParameter k t (r j)) :=
  differentiable_pi.2 fun j => (differentiable_apply ((segmentPosition k).symm (r j)).1).const_add _

private theorem reversedSegmentParameter_inversion_affine
    (σ : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hσ : ∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩))
    (ab : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)))
    (hab : ab ∈ permutationInversions _ σ) :
    ∃ ℓ : (Fin m → ℂ) →L[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ t,
      reversedSegmentParameter k t ab.1 - reversedSegmentParameter k t ab.2 =
        ℓ t + (reversedSegmentParameter k 0 ab.1 - reversedSegmentParameter k 0 ab.2) := by
  classical
  obtain ⟨a, b⟩ := ab
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective a
  obtain ⟨⟨j, d⟩, rfl⟩ := (segmentPosition k).surjective b
  obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff _ _ _).mp hab
  have hij : i < j := by
    rcases (BlockShape.finSigmaFinEquiv_lt_iff (L := fun i => k i + 1) ⟨i, c⟩ ⟨j, d⟩).mp hlt with
      hij | ⟨heq, hcd⟩
    · exact hij
    · change i = j at heq
      subst j
      exact (lt_asymm (hσ i c d hcd) hinv).elim
  let ℓ : (Fin m → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj j
  refine ⟨ℓ, ?_, ?_⟩
  · intro h
    have h' := DFunLike.congr_fun h (Pi.single i (1 : ℂ))
    simp [ℓ, Pi.single_eq_of_ne hij.ne', Pi.single_eq_same] at h'
  · intro t
    simp only [reversedSegmentParameter, segmentReversal_symm, segmentReversal_position,
      segmentParameter, Equiv.symm_apply_apply, Pi.zero_apply, add_zero,
      ℓ, sub_apply, ContinuousLinearMap.proj_apply]
    abel

/-- A product of nonzero entire inversion factors restricts to a
nonzero entire function of the reversed segment parameters. At `s` the
product factors into hyperplane forms through `s` and an entire factor
nonzero at `s`. -/
theorem exists_hyperplaneProduct_factor_of_segment_inversions
    (σ : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hσ : ∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩))
    (d : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) → ℂ → ℂ)
    (hd : ∀ ab ∈ permutationInversions _ σ, Differentiable ℂ (d ab) ∧ d ab ≠ 0)
    (s : Fin m → ℂ) :
    let f (t : Fin m → ℂ) := ∏ ab ∈ permutationInversions _ σ,
      d ab (reversedSegmentParameter k t ab.1 - reversedSegmentParameter k t ab.2)
    (∃ t, f t ≠ 0) ∧
      ∃ (L : List ((Fin m → ℂ) →L[ℂ] ℂ)) (q : (Fin m → ℂ) → ℂ),
        (∀ ℓ ∈ L, ℓ ≠ 0) ∧ Differentiable ℂ q ∧ q s ≠ 0 ∧
        ∀ t, f t = hyperplaneProduct L s t * q t := by
  classical
  let I := permutationInversions _ σ
  let ℓ (ab : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1))) :=
    if h : ab ∈ I then (reversedSegmentParameter_inversion_affine k σ hσ ab h).choose else 0
  let a (ab : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1))) :=
    reversedSegmentParameter k 0 ab.1 - reversedSegmentParameter k 0 ab.2
  have hℓ (ab) (hab : ab ∈ I) : ℓ ab ≠ 0 ∧ ∀ t,
      reversedSegmentParameter k t ab.1 - reversedSegmentParameter k t ab.2 = ℓ ab t + a ab := by
    simpa only [ℓ, dite_eq_left hab, a] using
      (reversedSegmentParameter_inversion_affine k σ hσ ab hab).choose_spec
  let u ab (t : Fin m → ℂ) := d ab (ℓ ab t + a ab)
  have hu (ab) (hab : ab ∈ I) : Differentiable ℂ (u ab) :=
    (hd ab hab).1.comp ((ℓ ab).differentiable.add_const _)
  have hnonzero (ab) (hab : ab ∈ I) : ∃ t, u ab t ≠ 0 := by
    obtain ⟨z, hz⟩ : ∃ z, d ab z ≠ 0 := by
      by_contra! h
      exact (hd ab hab).2 (funext h)
    have hsurj := LinearMap.surjective (f := (ℓ ab).toLinearMap) (by
      intro h
      exact (hℓ ab hab).1 (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v))
    obtain ⟨t, ht⟩ := hsurj (z - a ab)
    refine ⟨t, ?_⟩
    change (ℓ ab) t = z - a ab at ht
    simpa only [u, ht, sub_add_cancel] using hz
  have hDense : Dense (⋂ ab ∈ (I : Set _), {t | u ab t ≠ 0}) :=
    dense_biInter_of_isOpen (fun ab hab => isOpen_ne_fun (hu ab hab).continuous continuous_const)
      I.finite_toSet.countable (fun ab hab => dense_ne_zero_of_differentiable (hu ab hab) (hnonzero ab hab))
  obtain ⟨t₀, ht₀⟩ := hDense.nonempty
  have h₀ : ∏ ab ∈ I, u ab t₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ab hab =>
    Set.mem_iInter.mp (Set.mem_iInter.mp ht₀ ab) hab
  have hf (t : Fin m → ℂ) :
      (∏ ab ∈ I, d ab (reversedSegmentParameter k t ab.1 - reversedSegmentParameter k t ab.2)) =
        ∏ ab ∈ I, u ab t :=
    Finset.prod_congr rfl fun ab hab => congrArg (d ab) ((hℓ ab hab).2 t)
  obtain ⟨L, q, hL, hq, hqs, hfactor⟩ :=
    exists_hyperplaneProduct_factor_of_finset_prod I ℓ a d (fun ab hab => (hd ab hab).1) ⟨t₀, h₀⟩ s
  refine ⟨⟨t₀, ?_⟩, L, q, hL, hq, hqs, fun t => (hf t).trans (hfactor t)⟩
  change (∏ ab ∈ I, d ab (reversedSegmentParameter k t₀ ab.1 -
    reversedSegmentParameter k t₀ ab.2)) ≠ 0
  exact (hf t₀).symm ▸ h₀

end Langlands.NormalizedIntertwining.Archimedean
