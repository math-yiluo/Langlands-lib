# Compatibility after idèle insertion

`Langlands.Stabilization.Ordinary.Local.fullPlaceInsertion` proves
`FullPlaceInsertionStatement` for the full decomposition group comparison
in Arthur, *A stable trace formula III*, §8, pp. 121–122.

Reading the coordinate of an idèle supported at $w$ returns the given
element at $w$ and $1$ at any distinct finite place. Applying the inverse
coefficient isomorphism gives the identity in the first case and the zero
map in the second.

Write $d$ for the decomposition homomorphism at $w$. The inverse of
`uniquePlaceCompletionAutEquiv` is $d$, so `localTateTransport` gives the
existence and uniqueness of the normalized class and its Tate property.
It remains to compute the image of this class $a$ in degree two.

There are two ways to map $a$ to local Galois cohomology with coefficients
in the global idèle classes. One can insert, pass to the quotient, then
restrict along $d$. One can also pass first to the local multiplicative
group via $(d,q)$ and then take its single-coordinate map to idèle classes.
`groupCohomology.map_comp` reduces equality of these maps to equality of the
group and coefficient maps. Both use $d$ and the same local insertion
followed by the quotient.

By `FundamentalClass.localCompatibility_iff_classes` the second route gives
the restriction of $c_{E/F}$. The first therefore has that value as well.
Restriction along $d$ is injective by `LocalTateTransport.bijective` with
the identity coefficient isomorphism. Cancelling restriction proves the
global equality.
