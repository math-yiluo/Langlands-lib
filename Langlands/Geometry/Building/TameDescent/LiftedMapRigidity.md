# Rigidity for maps of reduced buildings

The comparison of two lifts uses maps into a common building whose images may
be proper subsets. `LiftComparison.MapsCharts` says that on each translated
source apartment the map is given by an affine map into a translated target
apartment. This property follows from a chart isomorphism and is preserved by
composition.

Under the apartment and root system hypotheses of `LiftComparison.unique`,
let $u,v$ have this property and be equivariant for the same map of point
sets. Suppose $v$ is injective and the image of $u$ lies in the image of $v$.
For a vertex $x$ of the distinguished apartment, choose $z$ with $v(z)=u(x)$.
Every element of the sharp fixer at $x$ fixes $z$ by equivariance and
injectivity. The vertex fixed locus theorem
`eq_of_vertex_of_fixed_by_sharpFixer_of_commonApartments` gives $z=x$.

The two affine descriptions take segment parameters to the same intrinsic
segment parameters in the target. Thus agreement extends from the endpoints
of any segment to the segment. Apply
`AffineRootSystem.forall_of_isVertex_of_lineMap`, which allows rank zero,
then equivariance on translates of the distinguished apartment.

For an unramified apartment lift $A$, `mapsCharts_lift` constructs the affine
map by `descentAffineMap`. The restriction on fixed points identifies it with
$A.e$, and equivariance of the building map gives the formula on each translate.
`lift_action` obtains a family of chart permutations whose common fixed set is
the image of the lift, using `range_buildingMap_eq_galoisFixed` and
`isChartIso_galoisQuotientAction`. By chart uniqueness `lift_range` gives the
same image for any family with these coefficient actions.
