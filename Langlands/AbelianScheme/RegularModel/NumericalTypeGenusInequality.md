# The genus inequality for the reduced intersection graph

Order the components by graph distance from the component carrying
the rational point, breaking ties by index. Each component other than
the root has an earlier neighbour, given by a shortest path to the root.
The earlier-neighbour sets assign every edge to the later endpoint.
Their total cardinality is the number of edges, and each intersection
number off the diagonal contributes once in the earlier-neighbour sum.

The reduced Euler formula then expresses the difference between the
reduced arithmetic genus and the sum of the cycle rank and geometric
genera as a sum of component differences. The geometric-genus term
of a component is bounded by the product of its constant-field degree
and its genus. For a component of constant-field degree `w`, the sum
of the preceding intersection degrees minus one is at least `w - 1`.
Every positive intersection degree is a multiple of `w`, and a nonroot
vertex has at least one preceding neighbour. The root has degree one.

Equality forces all of these component inequalities to be equalities.
Every earlier neighbour then meets the component in degree `w`.
When `w > 1` there is exactly one earlier neighbour.

For the separability conclusion, take the last component whose
constant field is inseparable. It has genus zero when equality holds
in the geometric-genus comparison. A later neighbour would have
separable constants, and their intersection of degree the later
component's constant-field degree would force the earlier constants
to embed into that separable field. Thus the inseparable component
has one neighbour, with intersection degree `w`. With multiplicities
one, the row equation makes the self-intersection `-w`. Numerical
minimality excludes such a component.

This is the numerical summation of the inequalities in the Stacks
Project, *Semistable Reduction*, Lemma 11.9 and equations (11.9.2)
and (11.9.3), version ed88ff78, pp. 44–45.
[Lemma 11.9](https://stacks.math.columbia.edu/tag/0CEA)
