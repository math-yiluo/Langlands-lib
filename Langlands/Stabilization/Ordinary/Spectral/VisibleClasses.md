# Pointwise finiteness on ordinary discrete support

In the ordinary discrete expansion of Arthur, *A stable trace formula I*, §3, p. 40, (3.6), consider the irreducible characters with nonzero coefficient at a fixed radius. This module gives a sufficient condition for their values on each projected test to have finite support. It applies to the ordinary indices used in *A stable trace formula III*, §9, pp. 129–132. The condition is `DiscreteComponent.FiniteProfiles` for each component at that radius.

## One trace term

`TraceTerm.visibleParts` selects isotypic parts whose irreducible class is in the prescribed set and whose irreducible character on the test is nonzero. The integrated operator on a chosen irreducible copy is nonzero. Otherwise its trace would vanish, and the trace would be unchanged on passing to the representative of the unitary class.

Take a nonzero image vector on each such copy. In the ambient representation it belongs to the corresponding isotypic part and hence to the closed selected span. The integral formula and `SelectedTrace.action_relations` put it in the space cut out by all finite linear relations between left translates of the test. Distinct isotypic parts are orthogonal. The chosen vectors are therefore linearly independent, so finite dimension of the translate space implies `finite_visibleParts`.

## The projected test

A nonzero collected coefficient requires occurrence in some trace term. `TraceFamily.finite_visible` takes the union of the finite images under the class maps of these terms. At a site, apply this argument to the common section of the central projection in each component, using `TraceTerm.finite_translateSpace` from `FiniteProfiles`. Restrict to the specified central character and take the finite union over components. Pulling back along an embedding of any subfamily proves `Site.locallyFinite_of_profiles`.

This yields the finiteness required by `Site.coordinates` even before restricting to an infinitesimal character. It does not bound the number of characters independently of the test, establish the profile hypothesis, or apply it to the extra endoscopic indices.
