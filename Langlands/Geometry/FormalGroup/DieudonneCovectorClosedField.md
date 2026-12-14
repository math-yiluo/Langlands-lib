# Affine reconstruction over an algebraically closed field

Let $T$ be a finite commutative group scheme over an algebraically closed field $k$ of prime characteristic $p$, killed by some $p^n$. `hasAffinePointReconstruction_of_isAlgClosed` gives the affine point reconstruction property of `DieudonneCovectorAffineReconstruction` for $T$. In particular the test algebra can have nilpotents.

`coordinateEndomorphism` bundles pullback of endomorphisms into the additive form of the convolution group of algebra endomorphisms of the coordinate ring. Its additivity is `coordinatePullback_add`. Since pullback sends the identity morphism to the identity algebra map, the $p^n$-th convolution power of that algebra map is the convolution unit. On a group-like $u$ the convolution product evaluates as ordinary multiplication of values, and the convolution unit evaluates to $1$. Thus $u^{p^n}=1$. Applying iterated Frobenius to $u-1$ gives zero.

The result now follows from `existsUnique_of_isAlgClosed` of `DieudonneCovectorSplitReconstruction`. The other inputs are the canonical reduction $\mathbb Z_p\to\mathbb F_p\to k$ and `finiteLength_of_finitePTorsion_groupScheme` for the primitive module.
