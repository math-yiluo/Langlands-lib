# Geometric diagrams and support at a noncompact parameter

Waldspurger, *Le lemme fondamental pondéré tordu*, §4.2, pp. 141–142,
uses a semidirect product to define compactness. Section 5.1(1), p. 147,
and §6.1, p. 158, reduce the comparison for noncompact parameters to
support. `GeometricLevi` connects the geometric torus equation to the
rational representatives used by `InducedRegular`.

The data give two coordinate maps. A point of the twisted Levi maps to a
geometric twisted point, and a point of the endoscopic space maps to a
geometric point of the endoscopic group. Both satisfy rationality with
respect to the fixed central cocycle and its endoscopic image. Each
matching diagram must give `DiagramOrigin.GeometricPair` in these
coordinates. This condition concerns the torus equation up to geometric
conjugacy. It places no compactness test on the coefficients.

`GeometricLevi.compact` uses the realization clause of
`DiagramCompactnessStatement` with the rational Levi as the common
group. `LeviCoordinates.closed` supplies the closed embedding into the
ambient overgroup. `LeviCoordinates.common` identifies the two powers
with images of a single rational Levi point. The geometric groups carry
the topology of affine points over the separable closure.

`GeometricLevi.excluded` applies `RegularGeometry.of_noncompact`.
On the main side any intersection with the unit would entail compactness
of the endoscopic parameter. On the auxiliary side the hypotheses supply
`AuxiliaryArgument.Projection` at each node. The construction is
conditional on the diagram theorem and the indicated coordinate and
projection data. It uses neither of the two Lie identities.
