# Extending the joint family

`simpleInfinity` proves `SimpleInfinityStatement`. It works with the
normalized spectral identity and Paley–Wiener hypotheses of
`SimpleSpectrum.Model`.

For each source index in the image choose a target index above it and
use its entire slice. Equality of two source points is a special case of
source equivalence. Reflection of equivalence and invariance of the
target family therefore give the required value for every choice of
preimage. Set the remaining slices equal to zero.

By saturation, equivalent source points either both lie over the image
or both lie outside it. In the first case use reflection again and in
the second both values vanish. Every slice over the image is a target
slice with the same variables and discrete size, so it is entire and
each uniform bound holds with the same constant and radius. The zero
slices are entire and satisfy the bound because the constant is
nonnegative. The image of the original finite support under \(\iota\)
bounds the new support.

Apply this construction to the stable transform of a test. The source
image hypothesis gives a test with the extended transform. By the
spectral transfer identity its transfer has the original stable transform,
so injectivity gives equality in the common stable space. Applying the
linear evaluation on rows proves the lifting assertion.
