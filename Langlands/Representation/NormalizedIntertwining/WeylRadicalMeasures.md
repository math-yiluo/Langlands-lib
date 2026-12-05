# Product measures for Weyl radical coordinates

Let \(w\) be the forward Weyl representative and \(w'\) the reverse
representative for the permuted block shape. The product \(t=w'w\) is diagonal
with signs on the diagonal, so `reverseWeylProduct_mem_leviSubgroup` places it
in the source Levi. Conjugation by \(t^{-1}\) carries the radical of the
twice-permuted shape to the source radical.

The common coordinates are the scalar entries of the noninverted upper
blocks in the permuted shape for the reverse permutation.
`commonRadicalPoint` and `forwardRadicalPoint` use conjugation by \(w^{-1}\).
`reverseRadicalPoint` uses conjugation by \(t^{-1}\). The common points lie
in both radicals. On the source side this follows by transporting the
common block pattern by \(w'\) before applying conjugation by \(t^{-1}\).

`sourceRadicalMeasure` and `targetRadicalMeasure` transport the scalar entry
measure by these conjugations and multiply it by the same prescribed
extended nonnegative scalar \(d\). For additive Haar measure on the
locally compact second countable scalar field with its Borel structure,
the target measure pushed to the ambient group is the image of the
product of common and forward coordinate measures under multiplication in
either order. The common coordinate measure carries the factor \(d\).
In the common-then-reverse order, the corresponding image is the source
measure pushed to the ambient group, assuming also invariance of the
scalar measure under negation.

## Provenance

The target formulas apply the complementary scalar entry shear of
`Langlands.Group.GL.BlockScalarRadicalMeasure`, followed by conjugation
via `Langlands.Group.GL.ConjugatedBlockRadicalMeasure`. For the source
formula, the signed reindexing of
`Langlands.Representation.NormalizedIntertwining.WeylRadicalTransport`
first carries the common coordinate measure to the complementary
pattern in the twice-permuted shape. The same scalar entry shear then
combines it with the reverse inversion coordinate measure.
