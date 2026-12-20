# Finiteness of the rational classes matching an auxiliary point

`matchingFinite` proves [MatchingFiniteStatement](MatchingRows.md). It uses
the geometric uniqueness hypothesis `NormClassStatement` as formulated in
[GeometricNorm](GeometricNorm.md).

Fix an auxiliary point in `NormData.rows` and let $L$ be the locus of its
rational matches. If $L$ is empty, the empty family of orbits covers $L$.
Otherwise choose $p\in L$ with regular model $m$. Its full twisted centralizer
$Z$ is smooth affine and commutative, and $Z^\circ$ is a torus. By [localToricComponentH1Finiteness](../../GroupScheme/Rational/LocalToricComponentH1.md),
$H^1(F,Z)$ is finite even when $Z$ is disconnected. The source
pinning over the algebraic closure supplies connected reductivity there.
By `IsConnectedReductive.of_fieldExtension` the source is connected reductive
over the ground field, hence smooth and locally of finite type.

Every $q\in L$ is geometrically conjugate to $p$ by `NormClassStatement`
applied to their common target and the chart's Weyl compatibility. By
[`StableRepresentatives.exists_finite_family`](StableRepresentatives.md),
finiteness of $H^1(F,Z)$ gives a finite family $s_i$ of rational points
whose twisted rational orbits cover this geometric class on rational points.
Indeed a geometric conjugator $x$ from $p$ to $q$ determines the cocycle
$\sigma\mapsto x\sigma(x)^{-1}$ in $Z(\overline F)$, and conjugators
with cohomologous cocycles yield rationally conjugate points. This step
uses the full centralizer. The proof does not require geometric innerness of
the twist or use the finite geometric outer order hypothesis.

`NormData.representatives_of_cover` restricts rational twisted conjugacy
to $L$. For each class in this quotient, choose a point of the class and
an index $i$ covering it. Classes assigned the same index coincide by
symmetry and transitivity of conjugacy. The quotient is therefore finite.
The chosen points of $L$ are regular by definition, and their image as a
finite set gives the required transversal. This construction does not
require that the original $s_i$ be regular or lie in $L$.
