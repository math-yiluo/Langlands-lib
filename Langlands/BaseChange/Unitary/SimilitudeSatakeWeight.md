# Satake weights on hyperspecial cosets

This integral form of the tensor comparison is derived from the normalized
Satake transform used in the similitude reduction of Clozel (1990), §6.1,
pp. 282–285.

For an unramified torus character, `diagonalWeight` is its value times the
positive square root of the Borel modulus. `satakeWeight` uses the diagonal
part of a chosen Iwasawa decomposition of the coset $gK$. When 2 is a unit
in the scalar ring, the Iwasawa projection sends the intersection of the
Borel and the level into the torus level. Thus two diagonal parts differ by
a torus level element. Both the character and the modulus give the same
value for either choice.

Right invariance under the open level implies local constancy, and a
compactly supported test times this weight is integrable. The normalized
Iwasawa integration formula now identifies the integral of a spherical
test times the weight with its Satake transform. For the norm pullback of
a character, the upper diagonal weight equals the ordinary weight at the
torus norm by compatibility of the half moduli.

`productWeight_integral` evaluates a finite sum of spherical tensors.
Expanding the integrand and integrating each tensor against the product
measure gives the sum of products of the individual transforms.
