# Recovering the pullback

`coverSquare` proves `CoverSquareStatement`, the compact-kernel argument
for Kaletha, *Covers of reductive groups and functoriality*, arXiv
2209.14357v2, Construction 2.7.1 and Fact 2.7.4(1)–(2), pp. 37–38.

First consider a map with the same kernel on both sides, acting by the
identity on this kernel. Pair the given map with the source projection.
This gives a homomorphism of extensions over the identity of the source
base into the pullback. It is bijective by `coverMap_bijective`. It is
continuous by its coordinates and proper since the pullback is Hausdorff
and the composite to the base is proper by `compactKernel_proper`.
The resulting closed bijection gives the homeomorphism in
`cartesian_of_over`.

In general, apply the universal property of the central pushout to the
map $z$ and the inclusion of the new kernel into the target. Their
images commute by centrality. The induced homomorphism is continuous by
the quotient topology and agrees with the prescribed maps on each
factor. On representatives $(b,a)$ its projection is the image of the
projection of $a$. The exact sequence from `compactPushoutAt` now lets
us apply the equal-kernel case. Agreement on both factors also proves
uniqueness.
