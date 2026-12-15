# Stabilization for compatible centralizer measures

`CyclicInductionOrbitalStabilization` treats $G=\mathrm{GL}_n(F)$ in positive
rank over a nonarchimedean local field of characteristic zero. Fix Haar
measure on $G$. Suppose $g_j$ are Schwartz–Bruhat functions supported on
regular elliptic elements of determinant degree zero, with all irreducible
discrete series traces tending to zero. Suppose that on a neighborhood of
such an element $\gamma$, all ordinary orbital integrals of $g_j$ agree
with those of $g_{j_0}$ for $j\ge j_0$, using any compatible centralizer
and quotient measures. Then every such orbital integral of $g_{j_0}$ at
$\gamma$ vanishes.

The proof `cyclicInductionOrbitalStabilization` changes from $G_x\backslash G$
to $G/Z$ near $\gamma$. `exists_regular_orbital_measures` uses commutativity
of regular semisimple centralizers and the quotient measure existence theorem
to obtain a compatible pair at each nearby regular elliptic element.

`exists_elliptic_orbital_mass` specializes the measure decomposition in
`EllipticCentralOrbitalConversion` to a single orbital integral. Fix Haar
measure on the center $Z$ and transport the compatible measure on
$Z\backslash G$ to $G/Z$ by inversion. For every elliptic $x$ and compatible
pair, `integral_centerQuotient_eq_mass_mul_orbitalIntegral` identifies the
integral over $G/Z$ with the ordinary orbital integral times the mass of
$Z\backslash G_x$. This quotient is compact and the compatible measure is
nonzero, so the factor is positive, finite and independent of the test.
Inversion invariance of Haar measure on $G/Z$ handles the conjugation
convention. Thus stabilization passes to this fixed measure on $G/Z$.
`cyclicInductionEllipticStabilization` gives zero there, and cancellation
of the positive factor gives the result for the original measures.
