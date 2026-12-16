# Plane density and the relative frame scale

Fix the normalized fiber measures of a Hermitian frame over a simple
rational division algebra with involution of the second kind and unit
coefficient $a$. For a compact subgroup $C$ of the finite adelic
isometry group write $x,y$ for the finite fiber masses of its projected
images at zero and at $a$, respectively. Let $z$ be the mass of the
finite null stabilizer above $C$ for the triangular measure built from
the finite line, shift and skew measures. Define

$$\texttt{frameFiniteRatio}=\frac{zx}{|\det L_a|\,y},$$

where $L_a$ is real left multiplication by the extended coefficient.
This factor includes the real determinant to account for the difference
between the two real orbit projections. Masses in this expression use
`ENNReal.toReal`.

`IsNormalizedFrameFamily.plane_density` assumes $y$ has nonzero real
value, and that the real null parameter balls have leading coefficient
$α$ for the triangular measure. The real line parameter must have the
specified variation and cover the identity neighborhood filter. The six
coordinate measures are σ-finite, with the adelic line, shift and skew
products Haar on their respective groups. Choose a common plane group
at a unit coefficient $t$ and a Haar measure on it of finite rational
domain mass.

Then some relative scale $r$ satisfies `HasFrameLineScale` and the
common plane ball masses, restricted by the pullback of $C$, have
leading coefficient $α\,\texttt{frameFiniteRatio}/r$ in the real
dimension of the stabilizer parameter space. The proof chooses product
ambient Haar and uses `null_uniformScale` and `plane_uniformScale` from
`HermitianUniformScales`. Their ratio gives $r$. The normalized family
provides the measure-preserving chart required by `realFrameBallCharts`.
The real products have matching first-order norms, and their projected
coefficients differ by $|\det L_a|$. Apply
`HasOrbitBallChart.transfer_stabilizer` using the two projection
splittings, `adelicFrameNullMeasure_cylinder` and `framePlaneBallMass_eq`.
The compact subgroup has measurable projected images by continuity.
