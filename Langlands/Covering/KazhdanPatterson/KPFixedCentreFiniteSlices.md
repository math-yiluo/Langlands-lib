# Extending ray comparisons one place at a time

`HasKPRestrictedRayComparison` is the eventual product trace identity of
`HasKPRayTailComparison` with the free tests restricted to prescribed support
sets. `HasKPFiniteSlices` fixes a free place $v$ and all the other free tests.
For all sufficiently large powers, it requires the selected indices with
nonzero ray trace and nonzero traces at every other free place to have their
$v$-components among a fixed finite list up to equivalence. This includes the
source index whenever it contributes. The list and the threshold may depend on
the fixed tests. There is no test imposed at $v$ in this finiteness hypothesis.

`HasKPRestrictedRayComparison.extend` gives the unrestricted identity assuming
this finiteness and local trace interpolation on finite families. This is a
formal consequence of the product form of the comparison. Induct on the set of
places with unrestricted tests. At the next place, replace the test by one with
prescribed support and identical traces on representatives for the finite list.
For sufficiently large powers each term either vanishes for reasons independent
of that test or has the same value by transport along an equivalence. The
identity for the replacement therefore transfers term by term, with no exchange
of limits. The lemma does not establish finiteness of the slices.
