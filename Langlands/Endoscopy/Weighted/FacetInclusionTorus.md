# Lifting torus actions through chart inclusions

`Langlands.Endoscopy.Weighted.FacetInclusionTorus` proves a single-field
lifting result for the full fixers of two charts. It isolates the part of
the argument for `InclusionCentralizerStatement` in `FacetInclusionCentralizer`
that starts with a torus representative of the enclosing action.

## The torus condition

For a chart `C` over `F`, `C.OnTorus g` means that the image of the
rational point `g` over the separable closure of `F` is `C.point h` for
some point `h` of the pinned torus. Here `C.point` includes the conjugation
that places the torus in the chosen apartment. This definition combines
`geometricSection` from `FacetApartmentRestriction` with `Chart.point`
from `FacetChart`. It imposes no condition on the valuations of the
characters of `h`.

## Fixation and lifting

`Chart.OnTorus.fixes` proves that if `g` is on the chart torus and fixes
one position `v`, it fixes every position `w`. The valuation height in
`Chart.Fixes` is independent of position. For the split bounds, write a
geometric Lie vector in chart coordinates. By `Chart.adjoint_point_expand`
in `FacetRadicalProof`, the toral part is unchanged and each root
coordinate is multiplied by its own character value.

For a root $a$ and depth $d$, take the vector supported on $a$ with the
same coefficient as the given vector. At $v$ use depth
$d' = d - w(a) + v(a)$, writing $v(a)$ for the value of the position
on the root. The bound for the vector on this line reduces to the
single inequality with threshold $d'-v(a)=d-w(a)$. The transformed
vector is supported on the same line. Applying fixation at $v$ therefore
gives both directions of the required bound at $w$ for this coordinate.
Combining these equivalences proves the result for the whole vector.

`Chart.Restricts.mem_range_of_onTorus` uses the torus clause of a chart
restriction to lift the geometric point. The inclusion is a closed
embedding, so `mem_range_of_geometricSection` descends the lift to `F`.
For an inclusion `i` of full fixers, `i.exists_lift_of_onTorus` applies
`Chart.Restricts.fixes_of_map` from `FacetLeviInclusion` at each position.
The lift of a torus element of the enclosing fixer thus belongs to the
smaller fixer and fixes the base position `v₀` as well. By `Chart.Base.points`
the latter condition is membership in the integral points of the smaller
base model.

## Action on the grades

Suppose `y` in the enclosing fixer fixes every embedded smaller grade
pointwise and `b` in that fixer is on the chart torus with
`U₀.gradePerm b = U₀.gradePerm y`. Then
`i.exists_gradePerm_lift_of_onTorus` gives a single element `x` of the
smaller fixer with

* `U.gradePerm x = 1`,
* `Y.C.Fixes v₀ x.val`, and
* `U₀.gradePerm (i.map x) = U₀.gradePerm y`.

Indeed, lift `b` as above. The third equality follows from `i.map x = b`.
For each depth, `subsystemLatticeStatement` supplies the compatibility of
coordinates used by `i.embed_action`. The image of a vector acted on by
`x` is the image of the original vector acted on by `y`, hence the
original image. Injectivity of `gradeEmbedding` gives the first equality.

These are deductions from the chart and action properties in the named
modules. The existence of a torus representative `b` for an arbitrary
`y` fixing the embedded grades remains a hypothesis here.
