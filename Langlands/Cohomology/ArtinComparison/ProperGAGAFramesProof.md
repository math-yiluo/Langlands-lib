# Algebraic frame atlases on smooth proper complex schemes

In the namespace `Langlands.Cohomology.ArtinComparison`, the theorem
`properAnalyticAlgebraFrameAtlas` proves
[`ProperAnalyticAlgebraFrameAtlasStatement`](ProperGAGAFrames.md).
Let `R` be smooth and proper over `ℂ` and let `s : complexHolomorphicSheaf R ⟶ A`
make the sheaf of commutative rings `A` finite locally free over the holomorphic
functions. The conclusion is `Nonempty (AlgebraicFrameAtlas s)`.

## Proof

The proof applies [`properAnalyticAlgebraFrameAtlasReduction`](ProperGAGAFramesReduction.md)
to [`properAnalyticLocallyFreeAlgebraization`](ProperLocallyFreeAlgebraizationProof.md).
The latter gives a finitely presented algebraic module `F` and an isomorphism
from its analytification to the underlying holomorphic module `analyticAlgebraModule s`.
The reduction transports local freeness across the isomorphism and applies
[`analyticLocallyFreeDescent`](AnalyticLocallyFreeDescentProof.md) to conclude that
`F` is finite locally free.

Choose an affine open cover trivializing `F`. The isomorphism carries the
analytified bases to frames of `A` on the complex points of the opens.
On an overlap, column `k` of the algebraic change of basis matrix expresses
the `k`-th basis vector of the second trivialization in the first basis.
Applying `complexAnalytification` to the entries gives the same formula
for the transported frames, as required by `AlgebraicFrameAtlas.frame_eq`.
This construction uses only the module structure induced by `s`.

## Source

In [SGA 1, Exposé XII, Théorème 4.4](https://arxiv.org/pdf/math/0206203v2#page=265)
(`sga1-arxiv-math-0206203v2`, printed pp. 249–250), essential surjectivity
gives an algebraic model for a coherent analytic sheaf on a proper scheme.
For vector bundles, local freeness descends by faithful flatness at closed
points as in the proof of [Proposition 1.3.1](https://arxiv.org/pdf/math/0206203v2#page=257)
(printed pp. 241–242). The Lean descent theorem uses the ranks of local
presentation matrices and a Schur complement to obtain free algebraic
modules near closed points. The Jacobson property extends the cover to
all scheme points.
