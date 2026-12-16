# Isogeny classes with a local marking on one virtual reference

Fix a regular triple in the division case, a virtual reference $Z$, a
Dieudonné theory, a family $\beta$ witnessing `Z.Differences`, and one
rational solution of the localization conditions. `Z.LocallyMarked` means
that the given virtual object is marked by a rational change on $Z$ whose
localizations are $\beta$. The marking includes the rational similitude
of polarizations and the intertwining conditions on the algebra and
Frobenius.

`VirtualReference.hasseObject` chooses a polarized virtual object for each
pair of ambient and relative Hasse classes. `hasseObject_changedBy` and
`hasseObject_realizes` record the marking and the comparison with the
local triple. The construction applies `harrisKottwitzVirtualChangeRealization`
to the solutions in `VirtualChange.hasseChange`.

`hasseObject_isogenous_iff` says two such objects are isogenous as polarized
virtual objects exactly for equal indices. The rational similarity criterion
`ChangedBy.isogenous_iff_equivalent` reduces this to separation of the
changes. `locallyMarked_iff_unique` identifies locally marked objects with
those isogenous to exactly one member of the family. Coverage of the
changes gives existence, and composing isogenies gives uniqueness. In the
other direction `ChangedBy.iff_isogenous` transports the marking.
The equivalence concerns objects admitting the indicated local marking.
