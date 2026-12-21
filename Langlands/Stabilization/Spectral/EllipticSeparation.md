# Separation and absolute sums from counted elliptic rows

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1205–1206, form the discrete coefficient of a pair
$(\nu,c^V)$ by Fourier inversion. At zero height the phase is one. The
coefficient includes the terms induced from proper Levi subgroups. The
following reduction combines the zero-height comparison of
`ProperSliceSeparation` with the summability argument in `FixedRadius`.
Grouping the pairs by a real function of $\nu$ is an additional operation.

`HasEllipticSelection` requires counted bases as in `EllipticRows` for
every compact open subgroup of the finite adelic points, embedded with
trivial infinite component. It concerns the main representation and the
source representation for each proper Levi. In each case the basis spaces
are the selected closed subspaces for the whole set of labels. These
labels are formed from a set of pairs of infinitesimal characters and
characters of the away level Hecke algebra. The inducing family is fixed
using one distinguished label $s$ throughout the sum. This is a hypothesis
on that family, including its behavior at the other labels.

`EllipticSeparationStatement` assumes `SliceInputs`, the two comparison
statements above, the proper family with its input data, a slice, the
level match, restricted tensors and `HasEllipticSelection`. It asserts
integrability of the tests and their restrictions to height zero, and
integrability of the selected traces at $s$. For every radius function
and value it gives absolute summability of the zero-height coefficients
indexed by pairs at that radius, with sum `atRadius` on the image labels.
The assertion permits a subset of the pairs. Application to the full
distribution requires a choice covering its labels and the same proper
operators across those labels.

The transfer and intertwining operators of the family satisfy `Realizes`
and `Standard`. For any such operators, subtracting the integral of the
proper sum `mwSum` from the coefficient at $s$ leaves the selected
compression trace in `DiscreteTermSeparation`. This uses the character
shift of the sliced test and the canonical label translated by $\xi$.
If $\xi=1$ the canonical label equals $s$. The statement does not supply
counted bases or identify a particular choice of radius.
