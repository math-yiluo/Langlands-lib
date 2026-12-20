# Local class sums for an embedded Levi

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1, pp. 149–151, uses a sum over rational classes
in the Levi and weighted integrals in the ambient group. The construction
here combines `GeometricLie`, `GeometricWeight`, `RationalLie` and
`LocalVertices` to give such a sum over a nonarchimedean local field $F$.

For $i:M\to G$ and $x\in\mathfrak m(F)$, `LeviClasses x` is the quotient
of rational points in the geometric $M$-orbit by rational $M$-conjugacy.
The coefficient field is the separable closure. `LocalOrbit i x` supplies
one transporter per class, finiteness of the class set, and closedness and
containment in $i(M(F))$ of each ambient stabilizer $J_c(F)$. The lemma
`point_change` uses the rational-class criterion on the two Levi endpoints
and equivariance of $di$ to relate any two choices by $i(m)$ with $m\in M(F)$.

Fix an integral model $B$ of $G$, a complete family $D$ of rational
parabolics with Levi $i$ and Iwasawa coverings for $B$, a linear map $p$
from the real dual of the rational character group of $M$ to a finite
dimensional real normed space, and an additive Haar measure $dv$ there.
`LocalOrbit.data` is `RationalLie.ofModel` on the images $X_c$ of the Levi
endpoints. Its class sum with coefficients $w$ and compatible quotient
measures is
\[
 \sum_c w(c)|D^G(X_c)|_F^{1/2}
 \int_{J_c(F)\backslash G(F)}
  1_{\operatorname{Lie}(B)(\mathcal O_F)}(\operatorname{Ad}(g^{-1})X_c)
  \operatorname{vol}_{dv}\operatorname{conv}\{-p(H_P(g)) : P\in D\}\,d\nu_c(g).
\]
The model fixes the ambient Haar measure by giving its integral subgroup
mass one. `weight` applies `LocalParabolics.weight_vertices` to remove the
common translation used to descend the vertices. `character` specializes
`GeometricLie.classWeight` to the inverse dual parameter, in the convention
of `KostantNormalizationStatement`. Identification with the transfer factor
requires the appropriate torus class map and normalization of $x$.

`LieSumData.Measures.Standard` requires each stabilizer to have a largest
compact subgroup of measure one. `LocalOrbitIndependenceStatement` states
that, for connected reductive $G$ and this normalization, the sum with any
fixed class function $w$ is independent of the transporters, parabolic
charts and compatible measures. The linear map, measure $dv$, vector $x$
and model are held fixed. The statement does not assert existence of these
choices. In particular, the constructor also accepts measures with other
normalizations for comparison under isogenies.

`LocalOrbit.family` takes such sums at all regular parameters and gives a
`LieUnitFamily` for `StandardTransfer`. Its support predicate is equivalent
by definition to the implication from lattice membership of a rational
conjugate to integrality of the parameter. No matching of parameters to
base points or choice of the relative projection is built into this
constructor. These identifications must be specified in applications.
