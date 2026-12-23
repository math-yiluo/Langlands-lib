# Realizing a pointed label on the original split curve

`PointedComponentBaseChangeStatement` is a compatibility result for
applying the geometric monodromy description of Ngô §5.4 in the
individual curve calculation of §§4.8–4.9 and §5.6.6.

Let two smooth curves over possibly different bases carry parameters
related by `ComparesParameters`. This means that the square of the
families over their parameter schemes is cartesian and the two evaluations
agree after projection. The toral scheme, coefficient space, splitting
scheme, action and regular open on the second curve are pulled back from
the first. Assume that the given map between regular bases commutes with
the inclusions and that the pointed labels on the second curve satisfy
`IsPointedMonodromy`.

Take a geometric point of the pointed space and a point over the same
algebraically closed field on the original regular base whose underlying
map is obtained by forgetting the lift and applying the comparison map.
For the specialized original parameter there is a `SplitComponent` with
the projected toral lift and projected splitting frame. Its inertia and
component stabilizer are exactly the two subgroups of the pointed label.
The projected toral lift maps into the original regular open.

This formulation keeps the mark in the comparison. The existence of an
equivariant isomorphism of the unmarked curves alone would leave the two
coordinates unspecified. The conclusion concerns a realization of the
given label and imposes no condition on other choices of mark.
