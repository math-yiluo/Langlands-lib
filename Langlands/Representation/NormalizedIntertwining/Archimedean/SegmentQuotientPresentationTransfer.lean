import Langlands.Representation.NormalizedIntertwining.Archimedean.EmbeddingPresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientChamber

/-! # Presentations on the archimedean segment slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
/-- Compatibility of the convergent integrals on a coarse chamber gives compatibility of
the unnormalized presentations everywhere on the segment slice. -/
theorem exists_segmentQuotientUnnormalizedPresentation {F : Type} [RCLike F] [MeasurableSpace F]
    {m : ℕ} (n k : Fin m → ℕ) (x : Fin m → ℝ)
    (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (μ : AdditiveHaarMeasure F) :
    let B := segmentBlockShape n k
    let C := permutedShape (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (segmentReversal k)
    let σ : Equiv.Perm (Fin C.length) := refinedPermutation B (segmentRefinement n k) τ
    let φ := reversedQuotientSegmentParameter n k x w'
    ∀ (J : Blocks F B) (ρ : Blocks F C)
      (P : MeromorphicFamily (B := C) ρ (permutedBlocks (B := C) σ ρ) id
        (permutedParameter (B := C) σ)),
      IsUnnormalizedPresentation μ (B := C) σ ρ P →
      (∀ i, IsAdmissibleGKModule ((permutedBlocks (B := C) σ ρ) i).gkRep) →
      ∀ (E₁ : ∀ t, InducedMap (B := B) J t (B' := C) ρ (φ t))
        (E₂ : ∀ t, InducedMap (B := permutedShape B τ) (permutedBlocks (B := B) τ J)
          (permutedParameter (B := B) τ t) (B' := permutedShape C σ)
          (permutedBlocks (B := C) σ ρ) (permutedParameter (B := C) σ (φ t)))
        (e₁ : CompactChart F B →ₗ[ℂ] CompactChart F C)
        (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ)),
        (∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f)) →
        (∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f)) →
        (∀ t, Function.Injective (E₂ t).1) →
        (∃ b : ℝ, ∀ t : Fin m → ℂ,
          (∀ ij ∈ permutationInversions m τ, b < (t ij.1 - t ij.2).re) →
          ∀ A', IsIntertwiningIntegral μ (B := C) σ ρ (φ t) A' →
            ∃ A, IsIntertwiningIntegral μ (B := B) τ J t A ∧
              ∀ f, (E₂ t).1 (A.1 f) = A'.1 ((E₁ t).1 f)) →
        ∃ U : MeromorphicFamily (B := B) J (permutedBlocks (B := B) τ J) id
            (permutedParameter (B := B) τ),
          IsUnnormalizedPresentation μ (B := B) τ J U ∧ (∀ t, U.den t = P.den (φ t)) ∧
          ∀ t f, (E₂ t).1 ((U.num t).1 f) = (P.num (φ t)).1 ((E₁ t).1 f) := by
  intro B C σ φ J ρ P hP hadm E₁ E₂ e₁ e₂ hE₁ hE₂ hi hcompat
  obtain ⟨b, hb⟩ := hcompat
  obtain ⟨c, hc⟩ := exists_segmentQuotientConvergenceBound n k x τ w' μ ρ P hP
  refine exists_unnormalizedPresentation_of_embedding (B := B) (C := C) μ τ σ J ρ φ
    (differentiable_reversedQuotientSegmentParameter n k x w') P hadm E₁ E₂ e₁ e₂ hE₁ hE₂ hi ?_
  refine ⟨max b c, fun t ht => ?_⟩
  obtain ⟨hreg, hIntegral⟩ :=
    hc t fun ij hij => (le_max_right b c).trans_lt (ht ij hij)
  exact ⟨hreg, hb t (fun ij hij => (le_max_left b c).trans_lt (ht ij hij)) _ hIntegral⟩

end Langlands.NormalizedIntertwining.Archimedean
