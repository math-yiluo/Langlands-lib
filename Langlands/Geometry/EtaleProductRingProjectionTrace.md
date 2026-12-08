# Étale torsor trace under projection to a coefficient factor

For a finite geometric étale torsor, restricting the section trace back to
the cover gives the sum of the deck translates. On a sheaf coextended along
a product-ring projection, evaluate this identity at an element of the
factor ring. Evaluation is additive and commutes with section restriction by
postcomposition. The evaluated identity is the deck sum for the original
sheaf. Injectivity of restriction to the cover identifies the two traces.

The degreewise section identity gives the trace square on injective
resolutions. Restriction and coextension give the same resolution complex in
either order, with the same augmentation in degree zero.
`cohomologyCoefficientCoextensionIso` identifies the two cohomology functors
using exactness and the section comparison. Transporting the trace square
through the equivalence of projection and coextension gives
`cohomologyFactorProjectionIso_cohomologyTrace`.

The inverse-image comparison expresses the same square for
`inverseImageTrace`. Naturality in the coefficient sheaf gives the square for
`stageTrace` with a reverse coefficient transition.
