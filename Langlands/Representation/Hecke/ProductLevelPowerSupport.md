# Support of tensors of positive Hecke powers

For an algebra homomorphism from a tensor product and an element `a` in the first factor,
`positivePowerTensorSpan` is the linear span of the images of `a^m ⊗ b`, with `m > 0`
and `b` arbitrary. The product of two generators adds their exponents and multiplies
their second factors. Bilinearity then shows that the span contains all positive powers
of each of its elements.

An element of the first factor that acts non-nilpotently through the tensor map
can be used in a trace projector. Restrict both modules along polynomial
evaluation at `a`. The polynomial variable acts non-nilpotently, so
[`TensorPowerTraceIsolation`](../../LinearAlgebra/TensorPowerTraceIsolation.md)
gives a projector with the variable as a factor. Evaluating the monomials after
multiplication by the variable puts the image of the projector in the positive
tensor span. Testing against a second-factor element that acts by a scalar on
the distinguished module gives that scalar times a positive integer in the trace
of each positive power against the test.

For a split compact open level, take `a` to be a normalized double coset of an element
`g` with Iwahori contraction. Each `a^m` is a scalar times the indicator of the double
coset of `g^m`, by [`LevelHeckeCompression`](LevelHeckeCompression.md). The away Hecke
algebra is spanned by double cosets. The transported product formula in
[`ProductLevelTensor`](ProductLevelTensor.md) therefore expands each tensor into
global double cosets whose representatives have first coordinate `g^m` for some
positive `m`. The proof uses a finitely supported linear combination of those
representatives to give a finite set and coefficients for an arbitrary element of the span.

Conversely, an element supported on representatives whose first coordinate belongs to
the first level is the image of `1 ⊗ b` for an element `b` of the second Hecke algebra.
The proof expands the element in the global double-coset basis and uses that each
first-coordinate double coset is the unit.
