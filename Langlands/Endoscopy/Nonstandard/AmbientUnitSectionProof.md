# Comparing the unit sum with the ambient section integral

`ambientUnitSection` proves `AmbientUnitSectionStatement` in
`GivenLaurentFamilies`. The comparison uses the integral model of the ambient
group and the actual embedding of the Levi. The measure transport follows the
argument of `Weighted.LocalOrbitSectionProof`.

Let $y$ be the ambient image of the base vector. The ordinary chart represents
its ambient stabilizer. Compose the inverse of the given torus isomorphism
with `LieSection.fibreIso` to identify $J$ with the stabilizer of the section
corresponding to $y$.

`LocalLieFamily.ambientBase_representatives` supplies rational representatives
of the separable orbit with the endpoints used by the family. For each endpoint
`ambientClasses` chooses a geometric transporter from $y$.
`GeometricLie.rationalClass_eq_iff` turns separation and coverage of the
endpoints into injectivity and surjectivity of the map to rational classes.
Using the inverse bijection to choose section representatives gives precisely
the initial endpoints after reindexing. In particular the class set is finite.

Use the spectral norm on the separable closure so that the field inclusion is
an isometry and induces the original topology. `lieSectionIntegral` with
`lieSectionCoordinates` gives the formula for the ambient unit integral.
The helper `reindex` pulls its measure data along a bijection and applies
`Equiv.sum_comp` to compare the sums.

The torus isomorphism induces a continuous group isomorphism $e$ on rational
points. Push the chart Haar measure forward along $e$. For each original
stabilizer identification $f_c$, use $f_c\circ e^{-1}$ on the new torus.
`map_transport` gives the original stabilizer measure after these two pushes,
so `compatible_congr` lets us use the family's quotient measures in the
reindexed formula. This proves the equality for the ordinary unit sum, before
multiplication by the discriminant factor.
