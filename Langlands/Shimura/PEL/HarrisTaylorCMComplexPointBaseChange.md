# Base change and uniformization of the Harris CM complex point spaces

The uniformization `CMHarrisComplexUniformization` uses the
\(\mathbf C\)-valued points of \(\bar X_U\) over \(\bar F\) with the
specified embedding \(\phi:\bar F\to\mathbf C\). Classical inverse
image uses the points of the complex scheme \(X_{U,\mathbf C}\).
`cmHarrisComplexPointBaseChangeHomeomorph` identifies these spaces
with their canonical point topologies.

The underlying equivalence is `ringPointBaseChangeEquiv` for
\(\bar F\to\mathbf C\) evaluated at \(\mathbf C\). The continuity and
openness results of `SchemeBaseChangeTopologyProofs` apply, and its
underlying base-change adjunction is natural in morphisms of relative
schemes. This proves
`cmHarrisComplexPointBaseChangeHomeomorph_naturality` for the level maps.

`CMHarrisComplexUniformization.baseChangedHomeomorph` composes the inverse
of this homeomorphism with the given uniformization. It identifies
\(X_{U,\mathbf C}(\mathbf C)\) with the product of the discrete index set
and `cmHarrisComplexPoints D C U`.
`CMHarrisComplexUniformization.baseChangedHomeomorph_map` combines the
two naturality laws. On the product the level arrow acts by the
identity on the first factor and the given quotient-tower map on the
second factor.

The underlying complex uniformization is the one described in
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), §III.1, printed pp. 91–92. The base-change
homeomorphism transports the supplied uniformization to the complex
point space of the scheme to which Artin comparison applies.
