# Compact restriction for holomorphic functions

`holomorphicFunctions` is the complex submodule of continuous functions on a
subset of \(\mathbb C^d\) whose zero extensions are complex differentiable
on the subset. On an open subset this predicate tests holomorphy using only
the germ of the function at each point. The submodule carries the induced
compact-open topology. `mem_holomorphicFunctions_iff` uses the
several-variable analyticity theorem for complex differentiable functions
to characterize membership by local analytic extensions.
`holomorphicRestriction` is the continuous linear map that restricts a
holomorphic function to a smaller open.

`isClosed_holomorphicFunctions` proves closedness of the holomorphic
submodule on an open when the compact-open topology is first-countable.
Convergence of functions is uniform on a closed ball contained in the
open. Cauchy's derivative estimate for differences of the functions
makes their derivatives uniformly Cauchy on a smaller ball. Completeness
gives a uniform limit of the derivatives there, and the theorem on uniform
limits of derivatives gives complex differentiability of the limit.

For `isCompactOperator_continuousMapRestriction`, a compact subset of
the source open has a compact thickening inside the open. Bounding the
supremum norm on that thickening defines a zero neighbourhood in the
holomorphic function space. Cauchy's estimate bounds the derivatives on
smaller balls about the compact subset. The mean-value inequality yields
equicontinuity, and Arzelà–Ascoli puts the restrictions in a compact subset
of the continuous function space of the compact subset.

`isCompactOperator_holomorphicRestriction` factors restriction through
continuous functions on the compact closure of the smaller open.
Closedness of the holomorphic submodule on the smaller open ensures that
the resulting operator is compact in that submodule. This is the scalar
compact restriction used in Cartan's argument for coherent sections.

`continuous_holomorphicIteratedFDeriv` bounds the norm of the iterated
derivative at a point by the supremum norm on a closed ball about the point
times a constant from the iterated Cauchy estimate. Linearity then gives
continuity at every holomorphic function in the compact-open topology.

[Cartan, *Un théorème de finitude*, §3](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
