# The two height domains of a realized tensor

The geometric realization uses the points of local components. The
projected realization uses the coefficient model of the completions of one
global component. This module compares the two presentations for a global
component \(i\) and a central datum `A` satisfying `Matches Z ζ i A`. The
same argument applies to an auxiliary central torus.

## Coordinates

`pointsEquiv G V i` is a multiplicative equivalence from the component
points at `G.indices V i` to `PlacesPoints F (G.component i).G V`. Its
forward map is `DiscreteDomain.points`. Its inverse inserts the given
coordinates in the adeles with the identity outside \(V\), then takes
`localPoints` using the component localizations.

In `toPlacePoints_atPlace` the component isomorphism and its inverse
cancel, as do the two directions of the coefficient comparison for base
change. In each kind of completion the remaining map is the adelic
coordinate projection. This identity and `atPlace_ofPlaces` prove the
right inverse law. For the left inverse law one also uses injectivity of
`toPlacePoints`, which follows from the component isomorphism, the
base change equivalence and the isomorphism of the coefficient algebras.

## Heights and evaluation

`height_pointsEquiv` is `DiscreteDomain.height_points` for the forward
map. In particular the product of the geometric local heights agrees
with the height computed after identity extension. `Matches.mem_domain`
uses the identification of the adelic central image and
`CentralFibre.mem_domain_map` for the induced torus to identify the
allowed heights with the range of the central map on real character
duals. When \(V\) contains all infinite places, `domain_indices` identifies
the geometric component with the one determined by its tuple of indices.
The two height conditions then agree by `Matches.mem_localDomain`.
Restricting `pointsEquiv` gives the multiplicative equivalence
`domainEquiv` between `Z.domain V (G.indices V i)` and `localDomain V A.Z`.

`level_domainEquiv` applies the point evaluation formula of `RealizedLevels`
and cancels the inverse of `pointsEquiv` against its forward map. This
equality holds before any membership assertion. With the hypotheses for
realization in `L.space`, `realize_domainEquiv` gives the same equality
for the realized test. `Target.realize_domainEquiv` uses
`TargetLevels.geometric_toLevels` to give it for the original target
tensors with the auxiliary character on the designated component `T.aux.index`.
The geometric realization here is `TargetLevels.geometric`, obtained by
including that summand by zero on other tuples.

For a discrete system, `geometric_atLevel` assumes `Coordinates.Fits` at
the given level. It identifies `DiscreteDomain.geometric` of the projected
tuple `h.atLevel f` with the geometric tensor evaluation on the whole
disjoint union. The proof reindexes that union by the global components,
transports each component along the equality of its place set with the
common place set, and applies `level_domainEquiv`.
