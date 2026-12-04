# The product of lifted block radicals inside a covered Levi

The determinant-power presentation maps tuples of covered block elements
into the covered Levi. Each canonical block radical maps into the
relative radical, and the tuples supported in single blocks generate the
product. This restricts the presentation map to the product of radicals.

Conversely, an element of the relative radical projects onto a linear
block diagonal element in the flattened radical. Its block coordinates
are in the individual radicals by the flattened unipotent comparison.
Choose their canonical lifts and take their image under the presentation.
The resulting element has the same projection as the original element.
Projection is injective on the lifted relative radical because it is
contained in the canonical split radical of the flattened shape.

The product presentation and its block-coordinate inverse are continuous.
The forward map factors through the linear projection followed by the
canonical section of the flattened radical. The inverse takes the
linear block coordinates and applies the canonical section in each block.

In the Lean file, `kpRadicalLinearEquiv` identifies the canonical lifted
radical with its linear projection, `coveredLeviPowerTupleHom` is the
determinant-power presentation, `kpRefinedRadicalProductHom` is its
restriction to the product of block radicals,
`kpRefinedRadicalProductHom_surjective` is the surjectivity argument above, and
`kpRefinedRadicalProductEquiv` is the resulting topological isomorphism.
