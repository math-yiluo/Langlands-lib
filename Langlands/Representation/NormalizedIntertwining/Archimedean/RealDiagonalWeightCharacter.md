# Projected characters of bounded weight modules

Let $C$ have a finite weight basis in paired coordinates as in `RealDiagonalWeightBasis`. Use a theta parabolic whose Lie algebra in those coordinates is block triangular for the grades $e$, whose Levi projection keeps the equal-grade entries, and whose grades are constant on each block and strictly decreasing from block to block. Restrict $C$ to the Levi and add a scalar Lie action $\alpha$ taking the value $a_b$ on the diagonal units in block $b$.

`realDiagonalWeightCharacter` treats a nonzero finite-dimensional Lie subquotient with scalar infinitesimal character $\psi$. Composing $\psi$ with `blockRealCenterProjection` gives the normalized paired character with parameter

\[
 j\longmapsto a_{b(j)}+w_j-\rho_n(j)
\]

for some weight $w$ satisfying `RealDiagonalWeightBounds` and weakly increasing within each block. Here $b(j)$ is `blockIndex B j`. The subquotient is expressed by a stable subspace and an equivariant surjection.

This is the argument of `RealSegmentTranslationLayerLowering` applied directly to the entire Levi restriction of a coefficient with known weights. Transport the infinitesimal character to the product of general linear Lie algebras and use `matrixLeviLowestWeight` to obtain a lowest-weight covector. For a diagonal unit subtract its scalar twist from the action on the stable subspace. In basis coordinates the remaining action is diagonal by `realDiagonalWeightCoordinate`. The elimination lemma `weight_of_subquotient` in `RealSegmentTranslationLayerFactors` then identifies the shifted covector weight with a single basis weight simultaneously on every diagonal unit. The real-part ordering survives subtraction of the common block scalar. Finally `blockRealInfinitesimalParameter_eq` converts the Levi character to the stated normalized ambient character.
