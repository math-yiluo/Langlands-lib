import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-! # Convergence chamber on the archimedean segment slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

/-- The real shift at position `a` in the reversed copy of segment `i`. -/
def reversedSegmentOffset {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℝ)
    (i : Fin m) (a : Fin (k i + 1)) : ℝ :=
  x i + k i - (a.rev : ℕ)

/-- The initial permutation and its inverse cancel, leaving the reversal of each segment. -/
theorem reversedSegment_reindex {m : ℕ} (k : Fin m → ℕ)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (i : Fin m) (a : Fin (k i + 1)) :
    (w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, a⟩))) =
      segmentPosition k ⟨i, a.rev⟩ := by
  change w' (w'.symm ((segmentReversal k).symm (segmentPosition k ⟨i, a⟩))) = _
  rw [w'.apply_symm_apply, segmentReversal_symm, segmentReversal_position]

/-- The parameter of the fine family after restoring the order of the segments and reversing
within each segment. -/
abbrev reversedQuotientSegmentParameter {m : ℕ} (n k : Fin m → ℕ) (x : Fin m → ℝ)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (t : Fin m → ℂ) :
    Fin (∑ i, (k i + 1)) → ℂ :=
  let B := segmentShape n k
  let B' := permutedShape B w'⁻¹
  let B'' := permutedShape B' w'
  let μ : Fin m → ℂ := fun i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
  permutedParameter (B := B'') (segmentReversal k)
    (permutedParameter (B := B') w' (permutedParameter (B := B) w'⁻¹ (segmentParameter k μ)))

/-- Each fine parameter is the coarse parameter of its segment plus its reversed shift. -/
theorem reversedQuotientSegmentParameter_apply {m : ℕ} (n k : Fin m → ℕ) (x : Fin m → ℝ)
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (t : Fin m → ℂ)
    (i : Fin m) (a : Fin (k i + 1)) :
    reversedQuotientSegmentParameter n k x w' t (segmentPosition k ⟨i, a⟩) =
      t i + (reversedSegmentOffset k x i a : ℂ) := by
  change segmentParameter k (fun j => t j + ((x j + (k j : ℝ) / 2 : ℝ) : ℂ))
    ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, a⟩)))) = _
  rw [reversedSegment_reindex]
  let g (q : Σ j, Fin (k j + 1)) :=
    (((k q.1 : ℝ) / 2 - (q.2 : ℕ) : ℝ) : ℂ) +
      (t q.1 + ((x q.1 + (k q.1 : ℝ) / 2 : ℝ) : ℂ))
  change g ((segmentPosition k).symm (segmentPosition k ⟨i, a.rev⟩)) = _
  rw [(segmentPosition k).symm_apply_apply]
  simp only [g, reversedSegmentOffset, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

/-- The fine parameter on the segment slice is the refined parameter with the reversed shifts. -/
theorem reversedQuotientSegmentParameter_eq_refinedParameter {m : ℕ} (n k : Fin m → ℕ)
    (x : Fin m → ℝ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (t : Fin m → ℂ) :
    reversedQuotientSegmentParameter n k x w' t =
      refinedParameter (segmentBlockShape n k) (segmentRefinement n k)
        (reversedSegmentOffset k x) t := by
  funext j
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
  rw [reversedQuotientSegmentParameter_apply]
  let f (q : Σ j, Fin (k j + 1)) := t q.1 + (reversedSegmentOffset k x q.1 q.2 : ℂ)
  change _ = f ((segmentPosition k).symm (segmentPosition k ⟨i, a⟩))
  rw [Equiv.symm_apply_apply]

/-- The parameter map of the reversed segment slice is entire. -/
theorem differentiable_reversedQuotientSegmentParameter {m : ℕ} (n k : Fin m → ℕ)
    (x : Fin m → ℝ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    Differentiable ℂ (reversedQuotientSegmentParameter n k x w') := by
  apply differentiable_pi.mpr
  intro j
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
  simp_rw [reversedQuotientSegmentParameter_apply n k x w']
  exact (differentiable_apply i).add (differentiable_const _)

/-- On a sufficiently far coarse chamber, the fine presentation on the slice is regular
and equals the convergent fine integral. -/
theorem exists_segmentQuotientConvergenceBound {F : Type} [RCLike F] [MeasurableSpace F]
    {m : ℕ} (n k : Fin m → ℕ) (x : Fin m → ℝ)
    (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (μ : AdditiveHaarMeasure F) :
    let B := permutedShape (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (segmentReversal k)
    let σ : Equiv.Perm (Fin B.length) :=
      refinedPermutation (segmentBlockShape n k) (segmentRefinement n k) τ
    ∀ (ρ : Blocks F B) (U' : MeromorphicFamily (B := B) ρ
        (permutedBlocks (B := B) σ ρ) id (permutedParameter (B := B) σ)),
      IsUnnormalizedPresentation μ (B := B) σ ρ U' →
      ∃ b : ℝ, ∀ t : Fin m → ℂ,
        (∀ ij ∈ permutationInversions m τ, b < (t ij.1 - t ij.2).re) →
        let z := reversedQuotientSegmentParameter n k x w' t
        U'.IsRegularAt z ∧ IsIntertwiningIntegral μ (B := B) σ ρ z (U'.value z) := by
  intro B σ ρ U' hU'
  obtain ⟨c, hc⟩ := hU'
  obtain ⟨b, hb⟩ := exists_refinedChamber_bound (segmentBlockShape n k)
    (segmentRefinement n k) τ (reversedSegmentOffset k x) c
  refine ⟨b, fun t ht => hc _ ?_⟩
  rw [reversedQuotientSegmentParameter_eq_refinedParameter n k x w' t]
  exact hb t ht

end Langlands.NormalizedIntertwining.Archimedean
