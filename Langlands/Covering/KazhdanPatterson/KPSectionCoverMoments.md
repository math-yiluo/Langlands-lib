# Discrete spectral moments for cover sections

This is an internal reduction for the spectral side of spherical orbital
transfer. The adelic cover has a rational lift and a finite coefficient group
of exponent dividing the covering degree. The quotient carries a nonzero
finite invariant measure. A section takes a power index and a local test to
an adelic function.

`HasCoverSectionTrace` requires the selected functions to be smooth cover
tests with all translated radical integrals zero. Their integrated right
translations, multiplied by a fixed complex scalar, must be trace class and
have the indicated quotient traces. The quotient, measure and functions on
which these traces are computed are parameters.

`coverSectionMoments` assumes this trace condition, local separation on
irreducible summands, a continuous local homomorphism with the finite
translation formula `IsSectionExtension`, and `HasSectionProducts` with
archimedean factors at odd indices. The archimedean family has to satisfy the
scaled power law for any Haar measure, with smooth local slices for its
initial function. The result gives operator moments and coefficients that
are scalar multiples of irreducible admissible local distribution characters.

The proof uses unimodularity of the linear adelic points and the finite
central projection to obtain unimodularity on the cover. `ProductAssembly.invInvariant`
pulls right invariance back through the proper product homomorphism and
reads it off on each factor using compact neighborhoods of positive measure.
The translated radical condition puts all operator images in the common
closed space of `exists_coverSmoothing`. To apply `discreteSectionMoments`
there, the proof tests smoothing on closed invariant subspaces by summing
the archimedean function times a normalized finite level indicator over the
finite assembly fibers. `coverFiber_test` proves smoothness of each such
sum, so the common space gives the required Hilbert–Schmidt estimate.

For positive rank and `KPTraceCoverData`, `coverSectionModel` supplies the
local separation hypothesis at a finite place in the twisted realization.
It applies `kpDiscreteFiniteComponent` with the local splitting topology and
uses density of the isotypic occurrences on the closed summand.
