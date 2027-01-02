# Constructing the norm from the torus intersection

`alignedNorm` proves `AlignedNormStatement`. Let $b$ be the inverse of
the pinned twist. By `dualTorusAction`, conjugation by the endoscopic
element on the represented source torus agrees with the automorphism
`dualTorusAut` for $b$. Apply `matrixFixedTorus` to get the closed
inclusion $j$ of dual tori. Its cocharacters are precisely the fixed
cocharacters of this automorphism.

In Chevalley coordinates, `dualNorm` computes postcomposition by $j$
as an injective integral map. The cocharacter action of `dualTorusAut`
is the weight action of $b$. Thus the image of the map consists of all
fixed weights. By the inverse convention in `dualTorusAction`, these
are exactly the characters fixed by pullback along the pinned torus map.

Choose a twisted origin realizing the pinned lift by `pinnedTwist_spec`.
Together with the invariant character map this gives a `LatticeNorm`.
The character identity of `latticeNorm` and the dual point formula of
`dualNorm` identify its torus map on dual points with $j$. Composing
with the matrix representation and using its factorization gives the
claimed equality of matrices. The twist identity is the point formula
of `dualTorusAction`.
