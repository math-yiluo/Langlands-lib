# Proof of the archimedean Proposition I.9 for the triples of §I.11

Module
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentHeadProductIrreducibleProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. Its theorem
`segmentHeadProductIrreducible` proves `SegmentHeadProductIrreducibleStatement` (module
`Archimedean.GenericSegmentInputs`), for `GL_N(ℝ)` with `realParameterSystem` and for `GL_N(ℂ)`
with `complexParameterSystem`.

The statement covers the following situation. Let `δ_1, …, δ_q` be irreducible admissible
discrete series blocks, `δ_l` of `GL_{N_l}(F)`. Let `v_l` be real with `|v_l| < 1/2`, and let
`a ∈ ℝ` and `k ∈ ℕ`. Let `J_l` be a block realizing the segment representation
`J(δ_l, v_l + a, v_l + a + k)` (`IsSegmentQuotient`), that is, an irreducible quotient of
`δ_l[v_l + a + k] × ⋯ × δ_l[v_l + a]`. Then the `(𝔤, K)`-module of the induced representation
`J_1 × ⋯ × J_q` at parameter `0` is irreducible.

The source is Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.9, Proposition, printed p. 638, for the triples `(δ_l, v_l + a, v_l + b)` of §I.11, printed
p. 642 (`moeglin-waldspurger-1989-residual-spectrum`).

## Proof

The theorem only applies published results:

1. `segmentHeadProductIrreducibleReductionStatement` (module
   `Archimedean.SegmentHeadProductReductionProof`) proves
   `SegmentHeadProductIrreducibleReductionStatement`. This reduces the target to three
   premises:
   - MW Lemma I.8 (i)–(ii) for discrete series (`DiscreteSeriesSegmentDiagramStatement`);
   - the kernel property of maps into the reversed induction
     (`ReverseInducedKernelStatement`);
   - the dual form of Lemma I.8 (ii) used in step (4) of the proof of Proposition I.9
     (`DiscreteSeriesSegmentReverseEmbeddingStatement`).
2. The first premise is `discreteSeriesSegmentDiagram` (module
   `Archimedean.DiscreteSeriesSegmentDiagramProof`).
3. The second premise is `reverseInducedKernel` (module `Archimedean.ReverseInducedKernelProof`).
4. The third premise is the value of `discreteSeriesSegmentReverseEmbedding_reduction` (module
   `Archimedean.SegmentReverseEmbeddingReductionProof`), which proves
   `DiscreteSeriesSegmentReverseEmbeddingReductionStatement`, at four published theorems:
   - `discreteSeriesSegmentDiagram`;
   - `segmentQuotientExistence` (module `Archimedean.SegmentQuotientExistenceProof`): blocks
     realizing the segment quotients exist;
   - `segmentQuotientHermitianDual` (module `Archimedean.SegmentQuotientHermitianDualProof`):
     Hermitian duality of segment quotients;
   - `inducedHermitianTranspose` (module `Archimedean.InducedHermitianTransposeProof`):
     Hermitian transposition of maps between inductions.

The reduction proof page `SegmentHeadProductReductionProof.md` describes how the three premises
combine. At `s = 0`, Lemma I.8 gives a surjection `p` from the standard module onto the
induction of the `J_l`, and shows that this induction is nonzero. The dual form gives an
injection `ι` of that induction into the induction in reversed order. The kernel property
shows that `ι ∘ p` vanishes on the preimage of every proper submodule. So every proper
submodule is zero.

The theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only.
