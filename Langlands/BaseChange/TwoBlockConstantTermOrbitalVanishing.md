# Nonelliptic orbital vanishing from two-block constant terms

`twoBlockConstantTermOrbitalVanishing` proves
`TwoBlockConstantTermOrbitalVanishingStatement` for `GL_n(F)` with `n > 0`
over a nonarchimedean local field. A Borel measurable complex test function
has vanishing nonelliptic orbital integrals if its integrals along every
two-sided translate of each standard two-block unipotent radical vanish.
The statement uses the total Bochner integral for the radical and orbital
integrals. The conclusion applies to the supplied Haar measure on the group
and compatible measures on the centralizer quotients.

If an orbital pullback is integrable, the proof conjugates its regular
nonelliptic element into a two-block Levi with coprime block characteristic
polynomials. Conjugation transports the compatible measures and preserves
the integrability and value of the orbital integral. The centralizer of
the block diagonal element lies in the Levi. For compact `C`, the Levi
projection places the centralizer elements in `U C` inside a compact set.
The radical is abelian, so its Haar
measure is two-sided. The change of variables
`u ↦ δ⁻¹ u⁻¹ δ u` turns the radical integrals of the orbital pullback
into two-sided constant terms with another Haar measure. The integrable
orbital vanishing theorem then applies. For a nonintegrable pullback the
total Bochner integral is zero by definition.

`WeylTorus.integral_ordinaryOrbitMap_eq_zero_of_orbitalIntegralsVanishOffElliptic`
identifies the torus and the centralizer at a regular torus point. The
two orbit functions agree on representatives of the common left quotient.
The lemma gives the vanishing in the form used by the ordinary Weyl formula.

Clozel's *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), §3, Proposition 5(i) and its proof on printed pp.
108–109 (PDF pp. 119–120), use vanishing constant terms to obtain the
Selberg principle for square-integrable coefficients. This module implements
the orbital step for measurable functions. The constant-term identities for
the coefficient remain hypotheses of that step.

The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
