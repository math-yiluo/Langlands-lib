# Points of finite flat commutative group schemes over local rings

For a finite flat commutative group scheme over the spectrum of a local
ring, `exists_pow_eq_one_of_isFinite_of_flat` gives a positive integer
that kills every point on every test scheme over the base. The integer
is the rank of the affine coordinate algebra.

The finite morphism is affine, and the Hopf coordinate presentation
transports finiteness and flatness to the coordinate module. Over the
local base this module is free. Commutativity of the group law gives
cocommutativity of its Hopf algebra. Applying `pow_finrank_eq_one` to
the identity algebra map gives the rank-power formula on the affine
presentation. Precomposition with each test point and transport
through the group-scheme isomorphism give the asserted exponent.

For the field case and the finite locally free commutative case, see
Milne, *Algebraic Groups* (2017), Proposition 11.32 and the discussion
following Corollary 11.33, printed p. 221.
