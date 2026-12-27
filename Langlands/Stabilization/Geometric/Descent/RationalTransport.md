# Rational conjugation of the pure rows

The local component action in Arthur, *A stable trace formula II*, §1,
pp. 11–13, gives a necessary distinction between the transport of an
orbital measure and the invariance of a coefficient. This module separates
the two in the ordinary part of the calculation of (1.4), using the
normalization of *A stable trace formula I*, §1, pp. 18–19, (1.4).

`InvariantTerm.RawConjugation` is an explicit arithmetic input on the raw
coefficient. For a rational element whose localization lies in the group
of lifts of the centralizer, take any two pure rational unipotent points
in the distinguished descendant component. If their orbital quotients are
related by a measure preserving change of variables over that conjugation,
the raw values are required to agree. The two points need only be related
at the places in the given finite set. This input quantifies over the
measures before any choice of a system of representatives.

`LocalDescendant.transport_normalized` starts from conjugacy up to a local
descendant element and transportability of the source. Detection of
conjugacy by the target identifies its label with the translated label.
The common ratio condition then supplies the ratio equality for
`transport_of_conjugateAt`, with uniqueness from `determinesMeasure`.
This step works even for lifts that are only local.

`LocalDescendant.transport_pure` uses the point and measure identities of
`NormalizedRows` to express the same change of variables on the original
pure representatives. For rational lifts one can now apply the raw
invariance hypothesis. Together these deductions give
`InvariantTerm.RawConjugation.preservesRows` for every normalization of a
system with ratios constant on local orbits and transportable source rows.
