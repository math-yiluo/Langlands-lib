# The compact algebra with the compact Levi group

For a theta-stable parabolic with Levi $L$, `compactIntermediatePair` pairs
$\mathfrak k_{\mathbb C}$ with $L\cap K$. Its distinguished subalgebra is
the image of the complexified compact Levi algebra. Its real form and
adjoint action come from the compact pair for $K$, and its tangent curves
come from the compact pair for $L\cap K$. This construction supplies the
pair for relative cochains in the compact multiplicity calculation.

`compactTangent_span` takes the complex span of the compact tangent
vectors in the ambient algebra and pulls it back along the inclusion of
the compact algebra. Applied first to the ambient group and then to the
Levi, this gives the two spanning properties in
`compactIntermediate_compatible`. The adjoint derivative follows from
the ambient derivative after extending a linear functional from the
compact algebra. The remaining compatibility properties follow from
those for the two groups and equivariance of the compact Lie inclusion.

`compactIntermediateInclusion` enlarges the algebra to the full complex
Lie algebra at fixed group. `compactZuckermanMap` enlarges the group to
$K$ at fixed algebra. Both preserve the tangent curves by geometricity of
the Levi section and have continuous group maps.
