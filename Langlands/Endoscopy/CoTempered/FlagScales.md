# The two normalization fractions in the flag diagram

`FlagTorus.Frame.Rectangle.normalizedComparison` constructs the
normalization comparison used in AGIKMS, Theorem 6.5.1, p. 114,
when both determinant coordinates have a point of total moving order
one. The residue cardinalities of the parameter field and the group
field must agree. The two multipliers have the same self-dual measure,
pure grade and list of inversion fields for the same representative.

`langlandsFraction` uses the Langlands parameter of the residual
representation on the refined Levi. `arthurFraction` uses the Artin
representation associated to the residual Arthur parameter on the
maximal Levi. Both use the inverse Weyl lambda and both grades of
`SpectralFraction.reflection`. The two `MovingPoint` evaluations give
regular fractions on the respective unramified tori. No identity of
their quotient with a ratio of gamma factors is needed at this step.

`withBase` replaces the refined bottom scalar, preserving its compact
orbit mass. `withOuter` replaces the maximal scalar and uses that same
mass. `compareFractions` also allows other extensions of the two
fractions to the tori when their restrictions to the line are known.
The refined fraction supplies a point where its denominator is nonzero.
The two punctured disk results of `FlagCommon` then yield a common open
neighborhood. Applying `wingComparison` there proves the integral
comparison for the images with these particular normalizations.

The flag geometry, lattice description of the compact, two long
factorizations with compatible values at the identity, and regularity
of the maximal operator remain inputs. The construction does not prove
products of the six arrows away from the line, identify packet members,
or specialize the diagram at zero. Primitive determinant coordinates
are an explicit hypothesis of `normalizedComparison`.
