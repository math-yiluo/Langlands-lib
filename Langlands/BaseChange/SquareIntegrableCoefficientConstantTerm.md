# Constant terms of square-integrable coefficients of GLₙ

`squareIntegrableCoefficientConstantTerm` proves
`SquareIntegrableCoefficientConstantTermStatement`. Let `n > 0` and let `F`
be a nonarchimedean local field. For a square-integrable representation of
`GL_n(F)`, every smooth coefficient has absolutely convergent and vanishing
integrals over all two-sided translates of the unipotent radical of each
proper standard block parabolic. This is `HasVanishingConstantTerms`.
The field and representation carrier have independent universes.

The continuous group isomorphism from the rational points of the general
linear group scheme to the matrix group pulls back the representation.
The scalar split component has range equal to the rational-point center.
The induced isomorphism of central quotients sends Haar measure to Haar
measure and preserves square integrability of the coefficients.

The proof uses the diagonal torus with strictly decreasing cocharacter
coordinates and the standard integral compact subgroup.
`generalLinearPacketCompact` supplies the simultaneous standard basis and
finite Cartan covering. `generalLinearIntegralCompact` supplies the
minimal Iwasawa factorization for the same subgroup. The standard matrix
representation realizes the Schwartz space that is used in
`rationalSchwartzConstantTermConvergence`. The published discrete-series
coefficient theorem then gives both integrability and vanishing along
each proper standard rational radical.

A proper block shape corresponds to a proper simple-root subset by
`blockRootSubsetEquiv`. The continuous group isomorphism restricts to
an isomorphism of the corresponding unipotent radicals. Transporting
the given Haar measure along its inverse transfers the rational
integrability and zero integral back to each two-sided matrix translate.

Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), §3, proof of Proposition 5 on printed p. 109
(PDF p. 120), uses the vanishing constant terms of square-integrable
coefficients. The implemented proof specializes the rational-point
argument from the coefficient decay and strict Jacquet exponents in
Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après
Harish-Chandra* (2003), Proposition III.1.1 and Corollary III.1.2.
Proposition II.4.5 gives Schwartz radical convergence, and the
source's cuspidal coefficient inclusion appears in Theorem VIII.4.2
and Lemma VIII.2.1.
