# From conjugacy of charts to incidence of regular orbits

This gives geometric hypotheses for the use of
[Levi towers](LeviTowers.md) in the filtration argument of Moeglin
and Waldspurger, I.4.2, pp. 76–78 and I.4.11–12, pp. 95–101.
The criteria here are derived for the rational charts over a
nonarchimedean local field of characteristic zero.

## Proper inclusions and common regular points

`LeviCoordinates.IsProper` requires the ordinary Levi subgroup functor
to be strictly smaller than the full ambient group. Its twisted chart
cannot be surjective on rational points. Otherwise, translating by
the inverse origin would put every rational point of the ambient
group in the ordinary Levi. The latter is closed, so rational-point
density for smooth connected affine groups over a local field
(`SubgroupFunctor.range_le_of_localField_points`) gives containment
of the entire group scheme. For a [nested chart](NestedLevi.md),
injectivity of the upper chart then makes the composite a strict
subchart if the intermediate inclusion is proper. `Nested.degree_lt`
deduces strict increase of the [fixed Lie degree](TowerDegree.md).

`Conjugate` means that a single rational twisted conjugation takes one
chart onto the other, expressed by inclusions for the conjugator and
its inverse. The degrees agree by antitonicity in both directions.
`Conjugate.regular` also assumes
[`LeviSemisimpleDescentStatement`](SemisimpleRestriction.md).
Transporting an ambient regular model to the conjugated point then
gives a regular model in the new chart by `regular_of_ambient`.
Consequently a conjugate occurrence on the auxiliary group meets
every regular orbit from the original chart. In
`TargetLevi.not_avoids_of_conjugate` the central multiplier is the
identity and rational conjugacy implies geometric conjugacy.

## The two lists of charts

`SourceCharts` assumes a finite set of representatives covering all
source indices up to rational conjugacy, with distinct representatives
and complete lists of smaller cocharacter centralizers as in
[tower separation](TowerSeparation.md). Each further embedding there
must be proper and have a direct nested chart conjugate to a listed
source chart. Under semisimplicity descent and coherence of the source
measures, `SourceCharts.incidence` gives `SourceIncidence` with the
fixed Lie degree and the actual rational Weyl action. Conjugacy gives
the regular cover, strict degree increase gives the successive layers,
and `normalizes_withWeyl` supplies the action on rows.
`SourceCharts.separation` gives the interior orbit conditions with
the same degree.

`TargetCharts` assumes each relevant auxiliary chart followed by
a further stable restriction has a direct nested auxiliary chart.
Upstairs it must be rationally conjugate either to an irrelevant
occurrence or to a relevant one whose source chart embeds strictly into
the original source chart up to rational conjugacy. In the second case
the degree increases. In both cases the conjugate occurrence excludes
every common regular point from the [surviving locus](TargetGrading.md).
This proves `TargetCharts.incidence` assuming semisimplicity descent.
The criteria concern specified lists of charts and do not construct
endoscopic data or classify their conjugacy classes.
