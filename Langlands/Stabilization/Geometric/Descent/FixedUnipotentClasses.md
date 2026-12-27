# Lifted conjugation fixing unipotent classes

This is a criterion for transport in the component calculation of Arthur,
*A stable trace formula II. Global descent formulas*, §1, pp. 11–13,
around (1.4). The measure ratios use *A stable trace formula I. General
expansions*, §1, (1.4), pp. 18–19.

Fix a local descendant $d$ at a tuple $x$ of quotient points over a
finite set $S$ of places of a number field. `FixesUnipotentClasses`
requires that, for every lift $l$ of a rational component and every
unipotent tuple $y$ in the specified descendant component, $y$ and
`d.liftAut l y` be conjugate in that component. When the local rational
component group is trivial, $l$ belongs to the kernel and is the image
of a descendant point. Injectivity of the inclusion identifies the
lift action with conjugation by that point.

In particular, for any `InvariantTerm` with quotient $Q$ having simply
connected derived group in each component, the image of the rational
semisimple point is semisimple. The [semisimple centralizer
theorem](SemisimpleCentralizerProof.md) gives connectedness of its full
centralizer. This persists under localization by
`connected_localCentralizer`, so the local component group is trivial.
This proves `InvariantTerm.fixed_of_simplyConnectedDerived`.

## Transport of measures

Assume `FixesUnipotentClasses`. For a `UnipotentLift` the original and
translated points are conjugate. The geometric tests require all infinite
places in $S$, so height correction gives a conjugator $g$ in the height
subgroup. Thus the translated point represents the same orbital class.
Moving the original quotient measure by inverse left translation preserves
its integrability and all its orbital integrals. The moved measure gives
the original ratio on the translated point. By
[`RepresentativeRatios.rescale`](RepresentativeRatios.md) the measure
obtained by [transport under the lift](LiftOrbitTransport.md) also has
a nonzero ratio, possibly different. This proves `transportable` without
an extra hypothesis on the normalization of every local class.

For two lifted points related by `ConjugateAt`, the extra conjugation
in the descendant still leaves the ordinary class unchanged. In
`InvariantTerm.preservesRows_of_fixed` this forces the two indices in
`NormalizedRows` to coincide by distinctness of their classes. Hence
the raw scalar and the ratio agree for any raw function on these rows.
The term includes compatibility of lifted conjugation with the tests
and the unipotent basis. Using that compatibility, detection of
conjugacy by the normalized row and [uniqueness of the measure at fixed
ratio](OrbitalMeasureScale.md), `transport_of_conjugateAt` gives the
required transport to the prescribed row measure.
