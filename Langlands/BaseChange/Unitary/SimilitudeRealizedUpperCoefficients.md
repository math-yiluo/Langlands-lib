# Scalar and coefficient comparison at the upper place

The realization identifies the unramified scalar algebra with the extension of the global cyclic field to the prescribed completion. The upper matrix coefficient algebra is the tensor product of this scalar algebra with the base quadratic coefficient algebra. Applying the two semilinear ring isomorphisms to the corresponding factors gives `realizedUpperCoefficient`.

The pure-tensor formula sends upper scalars to the first factor and the base coefficients to the second. It intertwines the generator on the first factor and the involution on the second. Tensor induction proves both identities on the entire coefficient algebra.

The scalar and coefficient rings carry finite-dimensional module topologies over the respective base local fields. The module topology on each product of local fields agrees with its product topology by the scalar and coefficient topology lemmas. Applying `continuous_ringEquiv_of_moduleTopology` in each direction gives the two continuity comparisons.
