# Finite generation from a rank-one Iwasawa sum

Let a complex Lie algebra be the sum of a positive subalgebra, the line
spanned by a split element `H`, and a compact subalgebra. Assume `ad H`
preserves the positive subalgebra. The subspace
`rankOneQuadraticRemainder` of the enveloping algebra contains the generators
of degree one and the products of two generators with a positive factor on
the left or a compact factor on the right. Interchanging two generators
changes their product by a degree-one term.

The theorem `moduleFinite_of_rankOne_decomposition` supposes that a
finite-dimensional compact-stable space `F` generates a representation.
Let `W` be the span of `F + H F` over the positive enveloping algebra.
Every element of the quadratic remainder maps `F` into `W`. If a scalar
operator agrees with a nonzero multiple of `H²` modulo this remainder,
then `H² F` lies in `W`.

Commuting `H` with the positive generators shows that `H` preserves `W`.
For a compact generator acting on a positive generator times a vector
of `W`, the commutator is handled by the Iwasawa sum. This proves compact
stability by induction on the positive enveloping action. Thus `W` is
the whole representation, generated over the positive enveloping algebra
by any complex basis of `F + H F`.

This direct rank-one proof uses the supplied quadratic relation and the
enveloping commutator identity. For context on finite generation over the
nilpotent enveloping algebra, Stafford and Wallach recall Osborne's
general theorem in §1, p. 334 and Theorem 5.2, p. 340.
[Stafford and Wallach, *The Restriction of Admissible Modules to Parabolic Subalgebras*](https://doi.org/10.2307/1998963)
