# Algebraic normalization of Iwasawa coset sums

The normalized Satake transform in Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §4.2, printed pp. 146–147, multiplies each torus coefficient by the half modulus. A multiplicative weight on the exponent lattice extends to a map of group algebras. Composing with `IwasawaValuation.satake` gives algebra homomorphisms whose coefficient functions are precisely `linearSatake` and `unitarySatake` for the chart exponent functions.

The norm pushforward of the linear transform uses the unitary weight on each norm fibre. This follows termwise from `unitarySatakeWeight_normExponents`. The remaining scalar in each fibre is a sum of the rational values of the linear Hecke function.
