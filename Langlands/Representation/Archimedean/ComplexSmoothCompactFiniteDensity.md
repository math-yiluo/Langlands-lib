# Compact-finite density in complex genuine smooth vectors

The smooth vectors with finite unitary orbit span are dense in the
genuine smooth carrier of any jointly continuous Banach representation
of \(\mathrm{GL}_n(\mathbb C)\). The topology includes every real
matrix derivative word.

A polynomial weight on the unitary group has finite left orbit span.
For coordinate functions this follows from degree preservation under
left translation, and the finite-orbit weights form a star subalgebra.
Smooth weighted integration intertwines left translation of the weight
with the unitary action on the averaged vector, so polynomial averages
are compact-finite.

If a smooth vector is outside the closure, locally convex separation
gives a continuous linear functional vanishing on that closure and
detecting the vector. The scalar compact orbit coefficient of this
functional integrates to zero against every polynomial weight by the
averaging formula. `UnitaryFinitePolynomial` then gives its vanishing by
polynomial density. Evaluation at the identity contradicts separation.
This proof uses the smooth orbit integral of `SmoothCompactOrbitIntegral`
and the separation argument of `RealSmoothCompactFiniteDensity`.
