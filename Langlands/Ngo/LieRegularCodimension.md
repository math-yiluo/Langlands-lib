# From a regular family to a local dimension bound

Use the affine presentation of the Lie scheme as the spectrum of the
symmetric algebra of the identity cotangent space. For an extension field
$K$, the kernel functional of a Lie vector gives a $K$-point. Its evaluation
prime is the image of the unique point of $\operatorname{Spec}K$ under
`Lie.vectorPoints`.

Assume the rank equality locus is open. Its complement is closed and
stable on field points under nonzero scalars. Indeed, `Lie.kernelFunctional`
is a linear equivalence, and `stabilizerDimension_smul` shows that the
dimension of the stabilizer fibre does not change.

Suppose three Lie vectors have the property that every nonzero tuple
of coefficients over any extension field gives a regular linear
combination. Naturality and linearity of the kernel functional identify
the combination with the evaluation used by `three_le_height_of_avoids`.
Applying that theorem to the complement gives prime height at least
three. For the affine Lie scheme this height equals the coheight of
the scheme point and hence the Krull dimension of its local ring.
