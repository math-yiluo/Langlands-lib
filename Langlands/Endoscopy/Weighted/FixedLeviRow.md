# The Levi interval in the fixed space

The Levi sums of C. Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, arXiv:2611.26750v1, §§16–17, use the real centres of
rational Levi subgroups. This module derives their indexing by the flats in
`OrdinarySplitting` from `InvariantCut`. The argument works in arbitrary
Euclidean coordinates for the real cocharacters.

`ambient` is the fixed subspace of the reference torus. `inside` views a
fixed flat as a subspace of `ambient`. Its image under the inclusion is the
original flat, so inclusion reflects order and `LeviSpaces.d_map` identifies
all the determinants of `fixedSpaces` with those of `spaces`.

For each absolute root, `relativeRoot` represents evaluation on the fixed
space by the inner product. `relativeRoots` takes the image as a finite set.
The common kernel of the resulting vectors for a Levi $L$ is its fixed flat.
The flat of a point $w$ is obtained by retaining just the roots of $L$ that
vanish at $w$.

For `InvariantCut.row` assume the relative roots of $L$ form a root set in
the sense of `GMFamily.IsRootSet`. Each intermediate Levi has an invariant
direction whose zero roots cut it out exactly. Conversely, the zero roots of
any fixed real direction define an invariant integral cut by `of_fixed`.
Intersecting with the roots of $L$ again gives such a cut. If its flat lies
in the bottom flat, order reflection puts the cut above the bottom Levi.
Thus `GMFamily.mem_leviSpaces_iff` identifies the finite set of Levi spaces
with the image of the entire interval up to $L$.
