# Functoriality of Picard points under a change of field

`picardTransport` proves `PicardTransportStatement`. It gives a change of
coefficients for the point quotient in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §8.2.2–3, p. 143. For an integral model $M$ of a
commutative group scheme $J$ over $F$, it sends
$$
  [a] \in J(L)/M(\mathcal O_L) \quad\longmapsto\quad
  [e_*a] \in J(E)/M(\mathcal O_E),
$$
where the denominators denote the images of integral points. The result
works for any $F$-isomorphism $e$ identifying the valuation rings of the
two valued extensions. This generality is internal to the comparison.

`rationalTransport_coeff` expresses the transport $e_*$ of rational points
of the base changes by applying the point functor to $e$. Composition
of algebra maps then proves `rationalTransport_extend` and
`rationalTransport_conjugate`. The first uses that $e$ fixes the base,
and the second uses $e\sigma=\tau e$.

For `rationalTransport_integral`, the criterion
`IntegralModel.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates`
tests integrality on all generic coordinates coming from the original
model. Evaluation of each coordinate at $e_*a$ gives $e$ applied to the
value at $a$. The valuation ring hypothesis therefore gives both directions
of the integral image comparison.

Surjectivity of $e_*$ now identifies the image of the first integral
subgroup with the second subgroup. `QuotientGroup.congr` induces the
multiplicative equivalence with the displayed formula. Every class has a
representative, so this formula determines the equivalence uniquely and
transfers the conjugation identity to the quotients. For any projections
to another model acting by the identity on representatives, both routes
around the square send $[a]$ to the new class of $e_*a$.
