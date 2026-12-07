import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernel

/-!
# Reduction of the archimedean Proposition I.9 to Lemma I.8 and its dual

Mœglin–Waldspurger (1989), §I.9, Proposition and its proof, p. 638, for `F = ℝ` and
`F = ℂ`, in the special case `SegmentHeadProductIrreducibleStatement` used in §I.11.

* `DiscreteSeriesSegmentReverseEmbeddingFor` is the dual form of Lemma I.8 used in step (4)
  of the proof of Proposition I.9: the induction `I(J, 0) = J_1 × ⋯ × J_m` of blocks
  realizing `J(π_i, x_i, x_i + k_i)` for discrete series `π_i` embeds into the induction of
  the same discrete series blocks with their exponents in increasing order.
* `SegmentHeadProductIrreducibleReductionStatement` derives
  `SegmentHeadProductIrreducibleStatement` from `DiscreteSeriesSegmentDiagramStatement`,
  `ReverseInducedKernelStatement` and `DiscreteSeriesSegmentReverseEmbeddingStatement`.

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The dual form of MW §I.8, Lemma (ii), for discrete series, as used in step (4) of the proof
of Proposition I.9 (p. 638), for the archimedean data `S` of `F`. Let `π_i` (`i < m`) be
irreducible admissible discrete series blocks of `GL_{n_i + 1}(F)` (MW §I.3), `x_i ∈ ℝ`, and
`J_i` a block realizing `J(π_i, x_i, x_i + k_i)` (`IsSegmentQuotient`). With
`μ_i = x_i + k_i / 2`, the segment `i` of `λ = segmentParameter k μ` lists the exponents
`(x_i + k_i, …, x_i)` of `J_i`. Assume `μ_i - μ_j < 1` for `i < j`. Let `w' ∈ S_r` be such
that `λ' = w'⁻¹ λ` has decreasing real parts, `π' = w'⁻¹ π`, and let `w₀` be the
order-reversing permutation. Then there is an injective map of `(𝔤, K)`-modules from the
induction `I(J, 0)` of `J_1 ⊗ ⋯ ⊗ J_m` to `I(w₀π', w₀λ')`, the induction of the blocks of
`π'` with their exponents in increasing order. -/
def DiscreteSeriesSegmentReverseEmbeddingFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    (∀ i j : Fin m, i < j → x i + (k i : ℝ) / 2 - (x j + (k j : ℝ) / 2) < 1) →
    ∀ w' : Equiv.Perm (Fin (∑ i, (k i + 1))),
    let S₀ := segmentShape n k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      permutedParameter (B := S₀) w'⁻¹
        (segmentParameter k fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ))
    Antitone (fun j => (lam' j).re) →
    ∃ ι : InducedMap (B := segmentBlockShape n k) J 0
        (B' := permutedShape (permutedShape S₀ w'⁻¹) Fin.revPerm)
        (permutedBlocks (B := permutedShape S₀ w'⁻¹) Fin.revPerm π')
        (permutedParameter (B := permutedShape S₀ w'⁻¹) Fin.revPerm lam'),
      Function.Injective ι.1

/-- The dual form of MW §I.8, Lemma (ii), for discrete series, for `GL_N(ℝ)` and for
`GL_N(ℂ)`. -/
def DiscreteSeriesSegmentReverseEmbeddingStatement : Prop :=
  DiscreteSeriesSegmentReverseEmbeddingFor ℝ realParameterSystem ∧
    DiscreteSeriesSegmentReverseEmbeddingFor ℂ complexParameterSystem

/-- Reduction of MW §I.9, Proposition, for the triples of §I.11, for `GL_N(ℝ)` and
`GL_N(ℂ)`: it follows from MW §I.8, Lemma (ii), for discrete series, from the vanishing of maps
to the reversed induction on proper submodules, and from the dual form of Lemma I.8. -/
def SegmentHeadProductIrreducibleReductionStatement : Prop :=
  DiscreteSeriesSegmentDiagramStatement →
  ReverseInducedKernelStatement →
  DiscreteSeriesSegmentReverseEmbeddingStatement →
  SegmentHeadProductIrreducibleStatement

end Langlands.NormalizedIntertwining.Archimedean
