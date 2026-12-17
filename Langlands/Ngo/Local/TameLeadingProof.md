# Integral units and rotation of a Laurent series

`tameLeading_spec` computes the chosen uniformizer using `Coordinates.map_u`.
Its Laurent expansion is the single monomial with exponent one and
coefficient one. For a power series unit the constant coefficient is nonzero,
and every coefficient of negative index vanishes after passage to Laurent
series. Hence its order is zero and its leading coefficient is the constant
coefficient. The base and integral coordinate identities transport this
calculation to constants and to units of the integral closure.

Conversely, take a field unit of order zero. Its `powerSeriesPart` has
nonzero constant coefficient, since that coefficient is the coefficient at
the order of a nonzero Laurent series. It is therefore a power series unit.
The inverse integral coordinate equivalence gives a unit in the integral
closure, whose image is the given field element by
`LaurentSeries.single_order_mul_powerSeriesPart` at order zero.

The coefficient identity in `IsGenerator` at index zero shows that the
conjugate of an integral unit has unchanged constant term. This gives order
zero and unchanged leading coefficient after conjugation. An arbitrary
field unit $x$ becomes such an integral unit after division by $u^{v(x)}$.
`tame_factor` gives this decomposition using the order homomorphism.
Applying the generator to the two factors separately gives the leading
coefficient multiplier $\zeta^{v(x)}$, with unchanged order. Constants are
fixed since the automorphism fixes the base field.
