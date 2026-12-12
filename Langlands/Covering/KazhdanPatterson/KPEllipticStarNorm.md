# The norms in the elliptic star sign

This calculation concerns the two entries of `kpStarSignFactor` in
[MetaplecticStarMap](MetaplecticStarMap.md). It supplies the norm identities
needed to scale an elliptic matrix in the quadratic sign formula.

For the irreducible separable characteristic polynomial $P$ of $g$, let
$x$ be the class of $X$ in $L=F[X]/P$. The constant coefficient gives
$N(x)=\det g$. In an algebraic closure, diagonalize $g$ and identify the
embeddings of $L$ with the distinct diagonal entries $d_i$ by their value
on $x$. The image of $(-1)^r P(-x)/(2x)$ at $d_i$ is the product of
$d_i+d_j$ for $j\ne i$. Multiplying over all embeddings counts each unordered
pair twice. Conjugation invariance of `kpRootSumDiscriminant` and its diagonal
formula identify the norm with $R(g)^2$. The ordered-pair rearrangement is
also used in `KPDiagonalStarSign`, and the scalar extension of the determinant
uses the entry calculation from `KPCoprimePowerStarSign`.

For the spectral local-field structure on $L$, `hilbert_norm` deduces the
quadratic projection formula from `hilbertNormResidueNorm` in degree two and
`hilbertNormResidue_quadratic` on each field.
