# Holomorphy of the normalized Borel constant term for compact-finite sections

`kpNormalizedConstantTermHolomorphyKFinite` proves the compact-finite version
of Kazhdan and Patterson, *Metaplectic forms*, Theorem II.1.3. It applies
`kpNormalizedConstantTermHolomorphyKFiniteStatement_of_inputs`.
The reduction incorporates the pole theorem for completed Hecke L-functions.

For a fixed compact-finite section, `kpContinuedConstantTermKFinite` gives the
continued Weyl expansion and the meromorphy of the Borel constant term.
`kpNormalizedIntertwiningHolomorphyKFinite` supplies holomorphic representatives
of the normalized intertwining integrals. `kpIntertwiningDivisorPairingKFinite`
pairs Weyl terms on the divisors where a twisted root character is trivial.
The reduction uses this pairing to cancel the possible poles of the sum,
including at intersections of these divisors. It chooses the neighbourhood
in parameter space before evaluating at a group element, so the same
neighbourhood works for every group element.

Thus at each point of the closed positive chamber outside the hyperplanes
$T_\alpha$, there is a neighbourhood $W$ on which the holomorphic representative
for each $g$ agrees with the Borel constant term multiplied by
$\prod_{i<j}\Lambda_{ij}(1+n(\nu_i-\nu_j))$ wherever $\nu\in W\cap U$ and
all the completed L-functions are analytic at the indicated arguments.
