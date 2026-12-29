# The derived center on maximal tori

In the quotient of Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, §4.2, the finite central
subgroup in the endoscopic group corresponds to the center of the
derived group of the ambient group. `CoverDiagram.MapsCenter` expresses
the needed direction of this compatibility for a comparison of tori,
on cocharacters evaluated at roots of unity.

`derivedCenter_point_iff` computes the image of the derived center on
geometric points as the intersection of the derived group and the kernel
of the adjoint map. This follows directly from the kernel presentation
in `CoverDiagram`. For a point on a maximal torus lying in the derived
group, `lift_derived_point` uses equality of the two presentations of
the derived subgroup. Surjectivity of the simply connected isogeny on
algebraically closed points gives a lift in the cover, and the pullback
square defining the inverse image torus gives a lift in that torus.

For a derived central point, the map of maximal tori into the adjoint
group also kills the point, by the commutative square and injectivity of
the target inclusion. `mapsKernel` uses these two conclusions to deduce
`QuotientCoordinates.MapsKernel` from `MapsCenter`. On the endoscopic
side it uses the point kernel equality in validity of the quotient pair
and compatibility of evaluation with the torus map.
