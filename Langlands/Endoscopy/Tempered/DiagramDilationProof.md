# Transporting the charts of an ordinary diagram

`Langlands.Endoscopy.Tempered.diagramDilation` proves
`DiagramDilationStatement`. It uses the geometric row and image parts
of `OrdinaryGeometry` and the support of the transfer factor.

The row locus is preserved even under multiplication by an arbitrary
unit of the field. Keep the geometric conjugator and the isomorphism
of pinned tori. Multiply the toral Lie coordinate by the image of the
unit in the extension field. Linearity of the adjoint action, the
differentials of the inclusions and the base change map proves the
new point equation. The differential of a character reads the second
coordinate of a dual number, which picks up this same scalar. Thus the
nonvanishing conditions on roots are preserved.

To transport a diagram, first check equality of the element centralizers
as subgroup functors. On each affine refinement the adjoint equation
persists under multiplication of its fixed vector by a scalar.
Applying this inclusion to the inverse scalar gives equality.
For a square dilation the discriminant still does not vanish, since
`discriminant_dilate` applied to the inverse dilation would otherwise
force the original discriminant factor to vanish.

`KernelRows.scaleChart` therefore keeps the maximal torus and its
inclusion, and multiplies its coordinate by \(a^2\). `scaleDiagram`
uses such charts for all three groups. The admissible torus map and
the lift realizing the inner identification are unchanged. Linearity
gives both coordinate equations. The accompanying `rootValue_dilate`
computes the change in each root differential on the common torus.
Inverting the dilation gives both directions of the image equivalence.

Finally the support axiom identifies matching with nonvanishing. On
matching pairs division by the original factor is reversible. On every
other pair both factors vanish by the image equivalence.
