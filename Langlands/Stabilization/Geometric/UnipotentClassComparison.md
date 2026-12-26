# Common place for restriction and extension classes

The return from one extra finite place in `GeometricGlobalTheoremOne`
uses the comparison of J. Arthur, *A stable trace formula I. General
expansions*, §10, pp. 139–140, with the local integrals of §8, (8.2).
The objective is the pair of elliptic assertions of §7, Global Theorem 1.

`PlaceData.HasClasses` requires, for each member at the identity part,
a parametrization of the unrestricted product and flag indices as in
`SourceGeometry`, the restriction column identities with their omission
criteria, and the local extension and class identifications. It allows a
finite set of exclusions for this comparison at each member, in addition
to those already attached to the member and its immediate auxiliaries.
There is no uniformity requirement over the entire coefficient system.

`PlaceFamily.avoid` enlarges each ambient exclusion set while retaining
the levels at the other places. The common-place lemma for this family
uses the induction rank decrease in coefficient recursion and the finite
sets of direct auxiliaries. Given a good place, `HasClasses.goodPlace`
uses exactly the levels reached with recursive goodness, supplies their
ordinary expansion and defers stable transport until stability of the
source terms is known. At that point `rowsOfClasses` and `addedOfClasses`
apply, and `SourceGeometry.transport` identifies the original distributions
by their restriction coordinates. If there is no identity part, the
coverage and closure conditions hold for the empty family.

`HeckeRealization.comparisonOfClasses` applies `geometricGlobalTheoremOne_of`
with the trace data at sets containing a finite place. At purely
archimedean sets it uses the exceptional set just constructed, the
system's elliptic inputs and the two descent hypotheses. The conclusion
is both unipotent and elliptic comparison for the specified member. This
is conditional on the stated trace, descent, local geometry and expansion
inputs and the named statements in that application. The argument does
not assume independence on purely archimedean admissible tests.
