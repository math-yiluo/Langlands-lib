# Stability of tests annihilating a dimension layer

`TraceImage.Separation.stability` proves `Stability` for every bound $n$ on the
dimension of the inducing Levi. Because evaluation at a test is linear on
distributions, both assertions reduce to the generators of `below M n`.

## Multiplication by a function of height

Fix an inducing family and parameter $s$. If the test $f$ annihilates the
layer, its trace vanishes at every parameter of this family. Use the
ambient chart based at the point of the inducing Levi and pull imaginary
parameters back along `projectLinear`. The twist identities in
`twistedInduction` identify an imaginary twist at $s$ with the family at
$s+\mathrm{pull}(t)$, including the operator at the origin. Hence the
imaginary traces of $f$ all vanish. They satisfy the eigencharacter
identity of `heightCutoff` at height zero, since the untwisted value
vanishes as well. Using the spectral probability measure of the full
lattice, that result gives vanishing for multiplication by any function
of the based height. Translating the function by the height of the Levi
point cancels the shift of origin, giving the required `multiply`.

## Translation by a central point

By `rationalCenterComparison`, a central rational point belongs to the
scheme center and therefore centralizes the split component of the Levi.
`leviSplitComponentCentralizer` puts the point in the Levi image. Its
preimage is central by injectivity. Applying temperedness to the identity
subquotient of the irreducible inducing representation gives a central
character. In the section model the central translation can be moved to
the left of the section argument, where the transformation law gives
scalar action by the product of the inducing factor and the central
character. The formula `twistedDistribution_leftTranslate_of_smul`
multiplies the original zero value by this scalar.
