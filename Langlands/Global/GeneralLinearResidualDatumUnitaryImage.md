# Imaginary intertwining images and Levi coefficients

`datumSquareForms` specializes `squareIntegrableInducedForms` to the
standard parabolic of a cuspidal datum. For a contour index $i$ and
purely imaginary block coordinates $z$, `IsUnitaryImage i v z u` means
that $v$ belongs to this space and some `IsRegularIntertwiningExpansion`
for the indicated intertwiner sends $v$ to $u$ at $z$. The expansion
represents the integral on a sufficiently regular chamber. Its meromorphic
coefficients have a common domain of holomorphy containing the imaginary
parameters. The formula for $u$ holds pointwise on the adelic group.

`exists_unitaryImage` uses `MainTermFamily.intertwiningSquareIntegrableExpansion`
to supply such an image for each square-integrable input. `IsUnitaryImage.mem`
uses closure of the submodule under finite linear combinations.

`HasUnitaryValues.eq_imagePairing` identifies a coefficient satisfying
`HasUnitaryValues` with `imagePairing` of the input and any such output,
where the input is the pullback of the section by `adelicHomeomorph`.
The pairing integrates the output times the conjugate of the input on
the product of the standard compact and the norm-one Levi quotient,
with the scale of the Gram contour.

The proof follows the construction of `exists_leviContinuation`, retaining
the expansion supplied by the image relation. The restrictions are in
$L^2$, so each product with the conjugated input is integrable. Moving
the finite sum outside the integral gives meromorphy. The imaginary bound
comes from `exists_imaginaryExpansion_pairing_bound`, and Fubini together
with the regular expansion gives the original `leviAverage` in the chamber.
This is a Levi continuation, so `HasUnitaryValues` gives its value at $z$.
Substituting the output formula finishes the identification.

`HasUnitaryValues.neg_of_images` transfers a sign between two outputs at
the same parameter to their coefficients by negating the integrand.
