# Indexing Jordan pairs by classes on the descendant

For the unipotent coefficients of Arthur, *A stable trace formula II.
Global descent formulas*, §1, (1.4), fix a semisimple rational lift $s$.
In the indexing of *A stable trace formula I. General expansions*, §2,
(2.4), consider only the equivalence with rational conjugator $1$.
This leaves the full conjugacy relation at $S$ in the connected
centralizer. The rational component comparison
`RationalComponentRatioStatement` identifies the relevant neutral
subgroup with the image of the chosen descendant.

`GlobalDescendant.pairEquiv` identifies rational unipotent points $x$ of
the specified component of the descendant with rational Jordan pairs at
$s$. The product $s\iota(x)$ has the required Jordan decomposition since
the image commutes with $s$ and the inclusion preserves unipotence.
The inverse is `GlobalDescendant.factor` by its uniqueness property.

For an invariant term $X$, `X.pairAt` applies this equivalence to the
chosen representative of each `UnipotentIndices` class. The local
unipotent factor of a pair is the image of the localization of its
global factor. By `inNeutral_iff`, every local neutral conjugator is
the image of a descendant point. Injectivity of the local inclusion
therefore identifies conjugacy of the two factors downstairs with
`ConjugateBy S 1` upstairs. Applying `UnipotentIndices.covers` and
`UnipotentIndices.eq_iff` proves `existsUnique_pairAt`. This uniqueness
precedes the further identifications by rational components and central
units in (2.6).
