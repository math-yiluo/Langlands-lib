# Rational periods for a full-degree action

For a complex abelian scheme of relative dimension $d$ with a rational action
of a field $M$ of degree $2d$, `regularCMFrame` identifies the regular module
of $M$ with the rational period module of a complex exponential system.
The Lie rank calculation in `LieProjectorBound` gives the dimension in complex
coordinates by restriction along the global sections isomorphism of the base.
The real period equivalence then gives rational dimension $2d$, so the regular
module criterion applies.

Given any regular period frame and an initial polarization, `exists_periodForm`
produces a Riemann form whose normalized rational form admits an away Weil frame
for the image of the polarization in rational homomorphisms. The proof uses
`complexPolarizationRiemann` with its sign, applies `unitWeilFrame` with both
scalars equal to one, and takes the away component of `splitWeilHom0Frame`.
This derives the complex comparison needed to transport a polarized CM model's
periods to the geometric special fibre.
