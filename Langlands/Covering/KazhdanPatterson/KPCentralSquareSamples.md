# Separated samples of square-integrable coefficients modulo the center

`KPCentralSquareSamplesStatement` assumes `IsSquareIntegrableModCenter` with a specified Haar measure on $G/Z(G)$. Fix a smooth dual vector $\ell$, a vector $v$ and a neighborhood $U$ of the identity in $G$. Then
\[
 \sum_i |\ell(\rho(g_i)v)|^2
\]
has a finite bound uniform over finite families for which $g_i^{-1}g_j$ belongs to $U Z(G)$ only when $i=j$.

This internal estimate follows by integration on the central quotient. In `kpCentralSquareSamples`, choose an open identity neighborhood $T$ fixing $v$ with $TT^{-1}\subseteq U$. Its image in the quotient has positive measure by openness of the quotient map. The left translates of this image by the samples are disjoint by separation. On each translate the descended coefficient norm is constant by the stabilizer property. The sum of the integrals of its square over these sets is bounded by the full square integral, which is finite by `IsSquareIntegrableModCenter`. Division by the measure of the image of $T$ gives the bound.
