# The scale character on smooth automorphic functions

The adelic character used to descend fixed-character automorphic forms is
smooth in the archimedean variable. On the real group it extends the constant
function on the norm-one slice by the prescribed positive scalar character.
`isSmoothReal_adelicScaleCharacter` applies the smooth extension theorem to
that constant. At a fixed finite adelic point the remaining character factor
is a constant, so `adelicScaleTwistSmooth` defines pointwise multiplication
on the archimedean-smooth functions.

The positive scalar exponential identifies a continuous scalar character
with \(t \mapsto \exp(ct)\) for some \(c \in \mathbb C\).
Along the real exponential of a tangent vector \(X\) with infinitesimal
multiplier \(\nu(X)\), the scale coordinate is
\(\exp(t\nu(X)/2)\). The resulting character has derivative
\(c\nu(X)/2\) at zero. The complex linear extension
`adelicScaleLieCharacter` is a scalar multiple of the differential of
the multiplier norm and vanishes on Lie brackets.

`smoothLie_adelicScaleTwistSmooth` applies the product rule along the
real one-parameter subgroups and extends it by complex linearity. On
the centre of the enveloping algebra, the resulting action is
intertwined by `Algebra.EnvelopingCharacterShift.centerShift`, so the
new centre orbit lies in the image of the original orbit span.
Right translation multiplies the twisted translates by scalars, which
preserves archimedean finiteness. Triviality of the character on the
rational diagonal and on compact finite subgroups preserves the two
invariance conditions. Together these give the automorphic operator
`automorphicAdelicScaleTwist`. Its finite action is multiplied by
`finiteScaleTwistCharacter`, and its complexified Lie action is shifted by
`adelicScaleLieCharacter`. Multiplying by the inverse character then
recovers the original form.

`inverseAdelicScaleTwist` applies the same construction with the
inverse character to positive-real-scalar invariant forms. Right
translation by a positive scalar then acts on the image by
`inversePositiveScaleCharacter`.

These are the differential and smooth-function identities for the positive
split-centre normalization in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties* (1992), §4.
