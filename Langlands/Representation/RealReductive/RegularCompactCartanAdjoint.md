# Adjoint fixed directions on a regular Cartan

`compactCartanInclusion` takes the centralizer of the compact Cartan in the identity component into the Cartan subgroup of the norm-one group. A compact Cartan forces the central split Lie subspace to vanish, so the identity component lies in the norm-one group.

The first nonzero Weyl discriminant coefficient on the identity component has index at most the Lie algebra rank, because small exponentials of Lie regular elements attain that index. At a regular point the order at zero of the characteristic polynomial of `Ad(g) − 1` is therefore at most the rank. Its eigenspace at zero has dimension at most that order. If a Cartan subalgebra is fixed pointwise, its dimension is the rank and these bounds identify the real fixed algebra with the Cartan. Complexification gives the same identification by taking real and imaginary parts.

`cartanRootCharacter_ne_one_at_regular` uses this fixed-space result and the adjoint action of the root character on a root line. A root character with value one would put the root line in the abelian complex Cartan, contradicting its nonzero weight. This argument uses the connected-component definition of the Weyl discriminant and the small-exponential result in `CartanExponentialRegularity`.
