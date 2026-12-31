# Comparing decompositions by shared vectors

This is an internal direct sum argument for the comparison in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421. It gives a way to identify the individual summands
once the totals have been identified. Only one family has to satisfy the
endomorphism criterion from `VoganBlockComparison`.

Let $B$ and $C$ be finite biproduct presentations of pair modules $X$ and
$Y$ with terms $F_a$ and $H_b$, and let $e:X\to Y$ be an intertwining
linear equivalence. `Biproduct.SharedBlocks` assigns an index $s(b)$ to
each $b$ so that there is a nonzero vector in $F_{s(b)}$ whose image in
$Y$ belongs to the included copy of $H_b$. Assume endomorphisms fixing a
nonzero vector in any single $F_a$ are invertible on that module.

Project the included $F_{s(b)}$ onto $H_b$ using $e$, then project back
using $e^{-1}$. The composite fixes the chosen vector, so is bijective.
If two different indices had the same assigned index, the composite for
one would kill the vector for the other. Thus $s$ is injective. If the
number of left terms is at most the number of right terms, $s$ is bijective.

Under this count bound, `diagonal` projects each $H_b$, transported into
$X$, onto the included $F_{s(b)}$. The sum of these blocks intertwines
and fixes one nonzero included vector in every left term. It is injective
by `Biproduct.injective_of_fixed_vectors`. Consequently the map from
$H_b$ to $F_{s(b)}$ is injective. Its surjectivity follows from the
bijective composite, proving `SharedBlocks.equivalent`.
