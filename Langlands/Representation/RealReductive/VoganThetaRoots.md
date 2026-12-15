# Cartan involution on the nilradical roots

`VoganCartan.thetaWeight` is pullback by the complex Cartan involution.
It preserves evaluation on compact real Cartan elements and negates it on
split elements. Since the real Cartan is the sum of those parts and its
complex span determines a weight, its fixed roots are exactly the imaginary
roots. Transporting the bracket identity for a root vector carries it to
the corresponding transformed root space.

On a noncompact imaginary root line the involution acts as $-1$. Indeed, if
$\theta Y+Y$ were nonzero it would span that line and the whole line would
lie in the fixed subalgebra. This would make the imaginary root compact.

The grading depends only on compact evaluation, so its positive roots are
stable under `thetaWeight`. For an imaginary root the split part of the trace
dual vanishes. Hence compact projection fixes the coroot, and positivity on
that coroot gives the same test for the weight and its compact restriction.
This proves `positiveImaginary_iff`, identifying the imaginary roots among
`nilRoots` with the positive imaginary roots used in the character differential.
