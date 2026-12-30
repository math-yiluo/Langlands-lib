# Residue fibres in affine coordinates

This module expresses the geometric fibres in `FacetOriginFibre` in
the coordinates used by `of_regular_coordinates`. The equivalence
`sectionCoordinates` first regards an integral section as an affine
point with coefficients in the base ring, then takes its algebra
homomorphism in `Lie.coordinateAlgebra`.

`reduction_eq_iff` identifies equality of reductions with congruence
on every element of the algebra. Projecting from the special fibre
pullback relates equality of reductions to equality of the two affine
points over the residue field. Naturality of `Lie.pointCoordinates`
then turns the condition into equality after composition with the
residue map.

For a shift with group element $H$ and a geometric point $a$,
`parameterPoint` takes the generic point $p$ of a section in these
coordinates to $aH^{-1}pH$. The image of the residue class of a
section $s$ is the left translate by $a$ of the shifted fibre over
the reduction of $s$. Both inclusions follow by undoing the
conjugation and using `reduction_eq_iff`.

`translated_of_detection` assumes the Henselian parameter selection
statement and detection of integral tangents by the functions with
tame realizations for `parameterPoint`. It uses the smoothness of
the model to obtain a smooth coordinate algebra, lifts each special
point by `reduce_surjective`, and applies the criterion on the
corresponding residue class.
