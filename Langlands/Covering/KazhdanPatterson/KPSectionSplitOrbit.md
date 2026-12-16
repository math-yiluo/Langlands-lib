# Split centre averaging on rational orbits

For positive $n$ and a Haar measure $\alpha$ on the positive real multiplicative group, `kpSectionSplitScale` is the complex scalar comparing the pushforward of $\alpha$ under $t\mapsto t^n$ with $\alpha$. The power map is a topological group automorphism, so Haar uniqueness gives a nonzero scalar and the change of variables in `kpSection_integral_pow`.

## Orbital identity

Let $x$ be a rational element with regular elliptic $n$th power. Take continuous, compactly supported tests on the full adelic linear group and its cover. Average each over the corresponding split centre with trivial character and measure $\alpha$. Then `kpSectionOrbitRelation_split_iff` identifies the orbital relation for these averages with equality of two iterated integrals in each common geometric normalization. At outer variable $t$ the inner integrals evaluate the linear test on the orbit of $x$ translated by split coordinate $t$, and the cover test on the projected orbit for $x^n$ translated by split coordinate $t^n$.

The proof uses the closed orbit embeddings for the norm-one group and the split centre quotient. On the cover side one first identifies the linear orbital parameter space with that of the lifted orbit. Taking the product of each embedding with the identity on the split factor and then applying the inverse splitting gives a closed embedding. The pulled-back test is therefore continuous with compact support and integrable for the product measure. Fubini puts the split integral on the outside. Changing variables there on the cover side absorbs precisely `kpSectionSplitScale`.

This is a consequence of the adelic splittings, the regular rational orbit geometry and Haar uniqueness.
