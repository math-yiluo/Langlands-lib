# Comparing the two compact kernels

`hyperCocycle` proves `HyperCocycleStatement` from
`Langlands.Endoscopy.Cover.HyperCocycle`. This is the comparison after
Definition 2.1.9 and at the start of §2.3 of T. Kaletha, *Covers of
reductive groups and functoriality*, arXiv 2209.14357v2, pp. 11–12 and 20.

The topology on the group of pairs is discrete, so Pontryagin duality
gives the compact Hausdorff topological group structure. `hyperClass_eq`
uses the quotient criterion $p^{-1}q\in B^1$, computing separately the
first projection and the cochain component. A character pulled back from
the quotient thus takes the same value on the two pairs. Applying the
circle inclusion gives the asserted equality with values in roots of unity.

To detect equality of two central pairs it suffices to take first
coordinates. `cocyclePull_injective` detects equality of the original
cocycles by lifting each test element under the surjection on modules.
`discreteDual_surjective` then extends characters from the image to all
pairs. The factorization follows by evaluating the two composite maps
on each cocycle, since the first coordinate of a central pair is exactly
the pullback along the given module map.
