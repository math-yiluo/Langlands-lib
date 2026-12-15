# Vanishing of a locally stabilized elliptic orbital integral

For a positive rank general linear group $G$ over a characteristic-zero
nonarchimedean local field, fix Haar measures on $G$ and $G/Z$, with $Z$ the
center. Write $Of(x)=\int_{G/Z} f(qxq^{-1})\,dq$.
`CyclicInductionEllipticStabilization` considers Schwartz–Bruhat functions
$g_j$ supported on the regular elliptic locus of determinant degree zero
such that the traces of every irreducible square-integrable representation
tend to zero on this sequence. Let $\gamma$ belong to that locus. If there is
a neighborhood of $\gamma$ on which $Og_j=Og_{j_0}$ for all $j\ge j_0$, then
$Og_{j_0}(\gamma)=0$.

The bilinear symmetry in `elliptic_integral_transpose` follows by Fubini.
For two elliptically supported test functions the nonzero integrand requires
$x$ in a compact elliptic set and $qxq^{-1}$ in a second compact set.
`exists_isCompact_centralConjugators` bounds the possible cosets by a compact
set. The descended conjugation map is jointly continuous, so compact support
justifies both exchanges of integration. Inversion on the central quotient
and inner conjugation on the group preserve the respective measures.

The proof `cyclicInductionEllipticStabilization` uses
`ellipticHeckeOrbitalLocalConstancy` at $g_{j_0}$ to find a compact open
neighborhood inside the given locus on which all the indicated orbital
integrals have constant value $Og_{j_0}(\gamma)$. Apply
`cyclicInductionEllipticPairing` to its real-valued indicator. By symmetry
the pairing is eventually the measure of the neighborhood times that value.
The measure is positive and finite, and the limit is zero.
