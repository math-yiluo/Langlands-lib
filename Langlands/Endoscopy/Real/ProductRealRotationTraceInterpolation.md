# Interpolation by one smooth test

Let $S$ be open in the norm-one group. For a locally finite measure $\mu$ and a complex function $b$ continuous on $S$, `sliceFunctional` is the complex linear map
$$f\longmapsto \int f(x)b(x)\,d\mu(x)$$
on `sliceTestSpace S`, the submodule of smooth compactly supported tests with support in $S$. Local continuity suffices for integrability on every such test by `integrable_sliceTest`.

Assume inner type and positive measure for every nonempty open set. Let $c_i$ be a finite family continuous on $S$, with linearly independent restrictions to $S$. Then `linearIndependent_sliceFunctional` gives independence of their functionals on `sliceTestSpace S`. Indeed, a linear relation among the integrals says that the same linear combination of functions pairs to zero on all these tests, by absolute integrability and the finite sum formula. Comparing to the global zero function, `ae_eq_of_sliceTests` shows that the combination vanishes almost everywhere on $S$. Continuity and open positivity give pointwise vanishing there. Independence forces all coefficients to be zero.

By finite dimensional duality the map of evaluations onto the coordinate space is surjective. Applying the interpolation lemma from `ProductRealRotationTraceIndependence`, `sliceTests_interpolate` obtains a single test supported in $S$ giving any prescribed list of complex integrals.

In `regularSlice_interpolate`, take $S$ to be `squareLocus` for a rotation model with continuous isomorphism and inverse, with a complex chart, independent frame forms, preconnected Cartan subgroup and the Cartan positive system hypothesis. For a strictly decreasing list of positive integers the shifted regular Weyl entries are continuous on the regular locus and hence on $S$. The independence of `squareEntry` now gives arbitrary prescribed integrals simultaneously over the assignments with the correct count of positive planes. No trace density hypothesis is needed.
