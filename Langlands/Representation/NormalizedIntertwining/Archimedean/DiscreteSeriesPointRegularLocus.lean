import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

/-!
# Regular loci for the reversal and the compositions

The segment reversal is regular at every center by the tempered inversion
cone. If the permutation after reversal preserves order within each segment,
the centers can be separated so that the resulting parameter lies in the
same cone for that permutation and for its composition with the reversal.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem tempered_restrictedHolomorphicAt_of_inversions
    (hT : TemperedHolomorphyOnClosedCone S) {c : Fˣ} {N : ℕ} {B : BlockShape N}
    {ρ : Blocks F B} (hρ : ∀ i, (ρ i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (ρ i))
    (τ : Equiv.Perm (Fin B.length)) {m : ℕ} {θ : (Fin m → ℂ) → Fin B.length → ℂ}
    (hθ : Differentiable ℂ θ) (s : Fin m → ℂ)
    (hs : ∀ p ∈ permutationInversions B.length τ, 0 ≤ (θ s p.1 - θ s p.2).re) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation S c τ ρ) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hT c N B ρ hρ τ (θ s) hs
  obtain ⟨Q, hQ, hQs, _⟩ :=
    exists_restricted_regular (IsNormalizedPresentation S c τ ρ) θ hθ P hP s hPs
  exact ⟨Q, hQ, hQs⟩

/-- In the segment diagram, the tempered inversion cone gives regularity of
the reversal at every parameter. Under condition (b) it gives a common regular
point for the cross-segment operator and the full composition. -/
theorem segmentDiagram_reversal_and_crossSegment_regularLocus
    (hT : TemperedHolomorphyOnClosedCone S) (c : Fˣ) {m : ℕ} (n k : Fin m → ℕ)
    (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i))
    (x : Fin m → ℝ) (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hσ : ∀ (i : Fin m) (a b : Fin (k i + 1)), a < b →
      σ (segmentPosition k ⟨i, a⟩) < σ (segmentPosition k ⟨i, b⟩)) :
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam := fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam := fun t => permutedParameter (B := S₂) w (lam t)
    (∀ s, IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam) s) ∧
      ∃ s, IsHolomorphicAt
        (IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam) s ∧
        IsHolomorphicAt
          (IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) (σ * w) ρ) lam) s := by
  intro μ S₀ w π' lam' S₂ ρ lam S₃ wρ wlam
  have hlam (t : Fin m → ℂ) (i : Fin (∑ j, (k j + 1))) :
      lam t i = segmentParameter k (μ t) i := by
    exact congrArg (segmentParameter k (μ t)) (w'.apply_symm_apply i)
  have hρ (i : Fin S₂.length) : (ρ i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (ρ i) :=
    hπ ((segmentPosition k).symm (w' (w'⁻¹ i))).1
  have hwρ (i : Fin S₃.length) : (wρ i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (wρ i) :=
    hρ (w⁻¹ i)
  have hdiff : Differentiable ℂ lam := by
    refine differentiable_pi.2 fun i => ?_
    change Fin (∑ j, (k j + 1)) at i
    simp only [hlam, segmentParameter, μ]
    fun_prop
  have hwdiff : Differentiable ℂ wlam :=
    differentiable_pi.2 fun i => differentiable_pi.1 hdiff (w⁻¹ i)
  constructor
  · intro s
    apply tempered_restrictedHolomorphicAt_of_inversions hT hρ w hdiff s
    intro p hp
    change Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) at p
    rw [hlam, hlam]
    exact zero_le_one.trans (segmentParameter_reversal_gap k (μ s) p hp)
  · obtain ⟨t, ht⟩ := exists_segmentParameter_reversal_separated n k σ hσ
    let s (i : Fin m) := t i - ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    have hμ : μ s = t := by
      funext i
      exact sub_add_cancel _ _
    refine ⟨s, tempered_restrictedHolomorphicAt_of_inversions hT hwρ σ hwdiff s ?_,
      tempered_restrictedHolomorphicAt_of_inversions hT hρ (σ * w) hdiff s ?_⟩
    · intro p hp
      change Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) at p
      change 0 ≤ (lam s (w⁻¹ p.1) - lam s (w⁻¹ p.2)).re
      rw [hlam, hlam, hμ]
      exact zero_le_one.trans (ht p hp)
    · intro p hp
      change Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) at p
      rw [hlam, hlam, hμ]
      obtain ⟨hp₁, hp₂⟩ := (mem_permutationInversions_iff _ _ _).mp hp
      apply zero_le_one.trans
      by_cases hw : w p.2 < w p.1
      · exact segmentParameter_reversal_gap k t p
          ((mem_permutationInversions_iff _ _ _).mpr ⟨hp₁, hw⟩)
      · have hwlt : w p.1 < w p.2 :=
          lt_of_le_of_ne (le_of_not_gt hw) fun h => (ne_of_lt hp₁) (w.injective h)
        have hσinv : (w p.1, w p.2) ∈ permutationInversions (segmentShape n k).length σ :=
          (mem_permutationInversions_iff _ _ _).mpr ⟨hwlt, hp₂⟩
        have hgap := ht (w p.1, w p.2) hσinv
        change 1 ≤ (segmentParameter k t (w.symm (w p.1)) -
          segmentParameter k t (w.symm (w p.2))).re at hgap
        simpa only [Equiv.symm_apply_apply] using hgap

end Langlands.NormalizedIntertwining.Archimedean
