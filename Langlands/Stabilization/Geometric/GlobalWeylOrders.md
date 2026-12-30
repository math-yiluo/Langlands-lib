# Transfer orders on a common Weyl family

Arthur's regrouping in *A stable trace formula I*, §10, Lemma 10.2,
pp. 133–134 and pp. 139–140 uses a common ratio of orders of localization
kernels and two different outer groups. `Comparison.Normalization` gives
representative data for both enumerations in `GlobalWeylFamily`. The
resulting `positions` and `orders` refer to exactly the same embeddings
of Levi and flag positions.

## Input at representatives

Use the global weights on the full list and the enlarged Levi lists.
At each base Levi the two Weyl orders must be the orders of the kernel
of the projection and the acting group. At each extension's marked flag
we require the corresponding identification for the prime Weyl group.
On the product side assume invariance of the Weyl orders and the triple
of transfer orders under translation of original pairs. On the flag
side the indices in a fixed extension class must have the same Weyl
orders and refer to the same ambient datum.

At the base Levi and at each marked flag identify the fixed centres
preserving the indicated subgroup, and give bijections on outer groups.
For the Levi the bijection is with the kernel of restriction. For the
ambient datum it is with the outer group of the selected global datum.
The ratio in the Weyl data is set by the kernel factor at the base Levi.
Assume the two character restrictions from the Levi to each ambient
pair as in `GlobalKernelDescent`.

## Propagation and descent

`Relative.invariant` expresses both a given position and the base
position as translates of the same original representative. This
propagates the two Weyl orders and all three transfer orders without
requiring the chosen lifts at the base to be identities. On flags,
`flag_at` supplies an index of the specified extension class, so
`prime_orders` recovers the prime Weyl orders and `datum` recovers the
ambient entry. In particular `atFlag` identifies the fixed centre at
the actual base flag of the orbit coordinates.

`ratio` uses `GlobalWeights.kernel_descent`, the localization argument
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.1–2, pp. 705–706. This gives the same kernel factor for
every ambient entry above the base Levi. The centre identifications and
outer bijections now supply the other two orders on both sides by
`GlobalWeights.orders_eq`. Finally `OrbitPositions.ofWeights` converts
the triples into the two required transfer weights. This construction
concerns the positions and their weights, before inserting rows of
orbital integrals or testing the omitted terms.
