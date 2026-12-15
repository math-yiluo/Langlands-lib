# Coordinates adapted to reduction on an orthogonal plane

`IsAdaptedFrameSplitting` requires a splitting for `frameRepresentative` in which the two standard columns of the plane are a reference for `framePlanePair`. In particular, if there is a nonzero isotropic column then the standard columns have zero norms and mixed pairing one.

For a nontrivial finite dimensional rational algebra where nonzero elements are units, `exists_adaptedFrameSplitting` constructs these coordinates at unit coefficient and level. Starting with `exists_frameSplitting`, use `IsHermitianColumnPair.exists_reference` on the perpendicular plane. The resulting independent columns span by `IndependentColumns.surjective`, so their `frameColumnChange`, acting trivially on the first coordinate, is bijective. Precomposing with it gives the desired splitting.

Two changes used for reduction lift to stabilizer elements when the coefficient is a unit.

* `IsAdaptedFrameSplitting.lift` realizes any rational pair with the standard Gram triple as the images of the standard plane vectors in these coordinates. The orthogonal sum formula and `IsHermitianColumnPair.combine_eq` show the change preserves pairings. Nondegeneracy then gives injectivity and finite dimension gives bijectivity. Conjugating back fixes the representative.
* `IsAdaptedFrameSplitting.scale` realizes reciprocal scaling by a nonzero real number and its inverse on the two extended plane vectors when the scale is one or the reference is hyperbolic. In the latter case the full pairing in adapted coordinates is `framePair` with the level as line coefficient. The identity extends to real triples by bilinearity on `extendedFrameBasis`. The two real factors cancel in each mixed term, so the conjugated scale is an isometry fixing the extended representative.
