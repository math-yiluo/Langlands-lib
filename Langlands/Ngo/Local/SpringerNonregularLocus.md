# Nonregular points on the reduced Springer quotient

`SpringerNonregularLocusStatement` compares the nonregular locus of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 3.7.1,
pp. 46–47, with its image on the quotient of Proposition 3.4.1, p. 43.
This is a derived comparison using openness of regularity, invariance
under the local Picard action and preservation of dimension by surjective
étale maps.

Let $K$ be an algebraic closure of a finite field $k$. Fix a split
pinning satisfying `GoodCharacteristic` and a `SpringerComparison`
as in the conventions of §1.1, p. 8 and the opening of §3, p. 38.
For any disc parameter, take a presentation of the affine Springer
fibre and a scheme reduction $X$ of that presentation. Suppose
$\pi:X\to Y$ is surjective and étale over $K$, and any two $K$-points
mapping to the same $K$-point are related by an element of the local
Picard group. This includes the identity on $X$ and surjective étale
lattice quotients with the indicated orbit description on $K$-points.

There is a reduced closed subscheme $Z\hookrightarrow Y$ such that
for every affine test $x:\operatorname{Spec} A\to X$ the corresponding
Springer family is regular if and only if the image of $\pi x$ misses
$Z$. The Krull dimension of $Z$ equals `complementDimension` for the
regular inclusion. This supremum uses monic integral affine families
that remain outside the regular part under every change of coefficients
to a nonzero algebra.

The comparison assumes the reduction and the map $\pi$ are given.
It requires no generic regularity hypothesis on the parameter and
does not assert the strict inequality of Proposition 3.7.1.
