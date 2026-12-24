# Rational descent modulo an apartment fixer

Let $K$ be the maximal unramified extension of a nonarchimedean local field
$F$ and $G$ an affine group over $F$ locally of finite type. Take integer
valuation building data for $G_K$ with semilinear apartment data. Write
$A$ for the image of the apartment and $G(K)^0$ for the zero subgroup
from an unramified zero datum. Suppose the centralizer functor of the
apartment torus agrees with that of $T_K$ for a closed commutative
subgroup $T$ of $G$ over $F$. In particular this applies if the apartment
is given by the base change of a special torus.

`PrasadApartmentCosetStatement` says that whenever $g\in G(K)$ satisfies
$g^{-1}\sigma(g)\in U=G(K)^0\cap\operatorname{Fix}(A)$ for every
$\sigma\in\operatorname{Gal}(K/F)$, some $u\in U$ makes $gu$ the image
of an element of $G(F)$. Here $\operatorname{Fix}$ means pointwise fixing.

This internal specialization of `UnramifiedSubgroupCosetStatement` is
motivated by the discrepancies in `PrasadUnramifiedTransporterStatement`.
Its link to integral models is the description of $U$ as a torus Iwahori
image by `UnramifiedZeroDatum.wholeApartmentZeroFixer_eq_centralizerTorusImage`
and the connected model in `unramifiedTorusIwahoriModel`.
