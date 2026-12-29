# Changing the placed pinning of a subgroup

Fix a subgroup inclusion \(j:H\to G\) satisfying `Chart.Subsystem` for
the root set \(S\). A placement identifies the torus of a pinning on
the geometric subgroup, after conjugation, with the given chart torus.
Different placements can use different pinnings. The comparison here
keeps \(j\), the ambient chart and the character labels fixed.

## One field

`Chart.Placement.change` applies `Chart.Restricts.of_comp` to the two
restrictions along \(j\), factoring \(j\) through the identity of \(H\).
In particular, `change_point` realizes each torus point on the other
chart with the same image in \(H\) and the same character values.
This gives `change_maxApartment` by keeping the ground-field maximal
split torus and its inclusion.

The expansion of either chart is `Chart.Subsystem.expand`. At the
unit vector for \(a\in S\) it gives the moved root vector, by
`Chart.Placement.expand_single`. Thus `change_realizes` transports
the torus condition using `change_point` in both directions and
retains the tangent and root descent laws. `changeCoordinates` keeps
the coefficient map. The rational lattices, strict lattices and
leading maps consequently agree by definition.

`changeCompact` uses the original subgroup and reduction homomorphism.
Its range and equivariance still hold with the same leading maps.
The full fixer condition and the nilpotent support condition for a
given grading are unchanged, as expressed by `change_full` and
`change_support`.

## Two fields

`TameCommonFacets.repin` takes a common model on a pair of placed
subgroup charts and changes the placements independently. It keeps
the transport and grid. At fixed positions with tame root values it
keeps the residual group, both full reductions and the witnesses to
the grading condition. To recover the split comparison for the new
first chart, `change_maxApartment` carries its maximal apartment
hypothesis back to the old chart.

`repin_reductions` records equality of the two reduction maps at such
positions. At an admissible position and depth, `repin_grading` also
identifies the grading selected by `FacetOrbitTests`. The maximal
apartment condition transfers in both directions, so the predicates
on gradings are pointwise equivalent. Extensionality and proof
irrelevance then identify their chosen witnesses.

At every fixed position and rational depth, `repin_compare`
identifies the graphs of the quotient comparisons on all pairs
of representatives. By `compare_mk_iff`, equality of their reductions
characterizes corresponding classes for either placement.
`repin_tests` gives equality of the pairs of inflated tests.
Finally `Restricts.repin` retains the two
original subgroup maps in a comparison with an ambient model. These
identifications use the common expansion in `FacetSubsystemPlacement`
and the definitions of comparison and inflation in `FacetTameCommon`
and `FacetTameTests`. They apply to a supplied common model.
