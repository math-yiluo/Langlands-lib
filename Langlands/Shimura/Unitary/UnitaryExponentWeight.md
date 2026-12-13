# Evaluating a normalized Satake identity

`exponentWeight` pairs a finitely supported function on matrix exponents with an arbitrary complex weight divided by the unitary half modulus. The denominator is nonzero since the prime is positive. Thus on a normalized unitary singleton this pairing simply multiplies the original coefficient by the chosen weight.

`UnitarySphericalBaseChange.sum_weight` applies this additive pairing to the defining Satake identity for spherical base change. On the linear side, mapping each singleton to its norm exponent preserves its coefficient. The normalization at that exponent agrees with the linear normalization by `unitarySatakeWeight_normExponents`. This gives the two finite sums directly, without any requirement that the weight be multiplicative. This calculation is derived from the chart normalization used in `UnitarySphericalFundamentalLemma`.
