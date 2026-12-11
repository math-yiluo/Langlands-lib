# The phase of the invariant integral on the imaginary-root cover

In an adapted positive system, complex conjugation preserves the complement
of the imaginary roots because the real part of each complementary root is
positive at the adapting element. The normalized denominator factors of
conjugate roots multiply to one. The fixed roots are real, and their factors
are positive after absorption of the real-root sign. Consequently the
product of the signed factors on this complement is the product of their
norms.

On a regular fiber, `invariantIntegral_adapted_phase` combines that product
with the change of second coordinate to express the invariant integral
using the imaginary-root denominator. Its modulus contribution is the
ratio of the full denominator norm to the imaginary denominator norm.
The change from the adapted system to the original system supplies the real
and complex sign. In `invariantIntegral_fourier_transfer`, the real signs
and second-coordinate phase cancel against the transferred inverse
character, leaving the parity of the number of complex root flips.

For `conj_imaginaryWeylDenominator`, every imaginary root character has
modulus one, and so does the second coordinate of its cover. Conjugation
of each root factor contributes a minus sign and the root character.
The product of these characters is the square of the second coordinate,
which cancels its inversion under conjugation. The denominator is nonzero
on the regular fibers because each root character there differs from one.
