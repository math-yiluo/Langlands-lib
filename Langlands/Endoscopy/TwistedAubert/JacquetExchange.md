# Support exchange on normalized Jacquet images

AGIKMS §4.3 uses a filtration of a Jacquet module by images of support
spaces. This module proves a sufficient criterion for exchange on that
filtration when the two support conditions can be checked on the
induced sections themselves.

`SupportExchange.common_average` concerns a smooth representation
of a topological group in which every finite subset is contained in a
compact open subgroup. Suppose vectors in two subrepresentations have
equal classes in the coinvariants. Their difference is killed by
averaging over a sufficiently large compact open subgroup. The common
average represents the same class and belongs to both subrepresentations.

`SupportExchange.Sections` imposes involutivity, stability of the
inverse images of the steps, and the lower-step and lifting conditions
on the original spaces. `Sections.descend` applies the averaging lemma
to the upper step and the inverse image of the partner's lower step.
It then applies the lower-step condition to the common representative.
The lifting condition passes directly to quotient classes.

For the column chart `L`, `GLComplex.Columns.sections` restricts the
support filtration to the unipotent radical and transports it to the
given representation. `mem_support` identifies the images with the
actual normalized Jacquet filtration. At a stable cut `stableValue_mk`
computes the twist on a class, and `sections_stable` uses preservation
of the radical. Thus `Columns.exchange` requires only the two
involutions and the two conditions on the sections. Its result yields
`QuotientDomains` by `SupportExchange.domains`.
