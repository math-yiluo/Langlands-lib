# Haar measure of the infinite adelic block radical

For a number field $K$ and a block shape $B$ with block sizes $n_i$, let $U$ denote the unipotent radical of the corresponding upper block parabolic over $K_\infty$. The measure `kpInfiniteRadicalHaar` transports the product of the additive Haar measures on the rectangular blocks $X_{ij}$, $i<j$, to $U$ by the inverse of the block coordinates. The construction works with any measurable structure on $U$ giving the Borel sets.

`kpInfiniteRadicalHaar_isHaarMeasure` applies `coordinateHaar_of_triangular` to the product measure. For right multiplication by $u$, the change in block $X_{ij}$ is
$$
u_{ij}+\sum_{i<k<j}X_{ik}u_{kj}.
$$
It only uses variables of strictly smaller block difference than $j-i$. The finite triangular translation theorem therefore proves right invariance as well, in `kpInfiniteRadicalHaar_isMulRightInvariant`. This is the block calculation used for single archimedean fields in `ArchimedeanParabolicHaarData`, here over the entire infinite adele ring.

For a Levi element $m$, `kpInfiniteRadicalHaar_map` computes the pushforward by conjugation by $m$. Each block goes to $m_i X_{ij} m_j^{-1}$. Applying `kpInfiniteRectangular_map` to each block and the finite product scaling formula gives the reciprocal of
$$
\prod_{i<j}\frac{|\det m_i|_\infty^{n_j}}{|\det m_j|_\infty^{n_i}}.
$$
Reindexing this product by the strictly upper pairs identifies the denominator of the pushforward factor with `infiniteLeviCharacter`.
