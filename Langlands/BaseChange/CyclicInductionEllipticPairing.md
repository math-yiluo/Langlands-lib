# Trace convergence tested against elliptic orbital integrals

Let $G=\mathrm{GL}_n(F)$ for a characteristic-zero nonarchimedean local field
and positive $n$. Write $Z$ for the center and take Haar measures on $G$,
$Z$ and $G/Z$. Suppose the Schwartz–Bruhat functions $g_j$ are supported on
regular elliptic elements of determinant degree zero, and every irreducible
square-integrable representation has traces on $g_j$ tending to zero.
For any fixed Schwartz–Bruhat function $h$ with the same support restriction,
`CyclicInductionEllipticPairing` gives
$$
 \lim_{j\to\infty}\int_G g_j(x)\overline{\int_{G/Z} h(qxq^{-1})\,dq}\,dx=0.
$$

The proof `cyclicInductionEllipticPairing` combines the elliptic character
expansion `ellipticSupportedOrbitalCharacterExpansion` with Fourier inversion
`exists_centralOrbitalAverage_sum`. The functions $f$ for which $g_j f$ are
integrable with integrals tending to zero form a complex vector subspace.
Membership depends only on the values on the union of the supports of $g_j$.
By `characterLocalIntegrability` and the trace hypothesis, this space contains
the character functions of the discrete series, with their local character
values on the regular locus. The expansion therefore puts the complex
conjugate of each unitary central orbital average of $h$ in this space. The
finite sum from Fourier inversion, divided after conjugation by its nonzero
normalization, gives the claimed pairing on the indicated determinant slice.
