# Comparison of standard intertwining operators in stages

`StageIntertwiningStatement` isolates the operator comparison used by
[StageCompressionStatement](StageCompression.md). It assumes nested
[descent geometry](DescentGeometry.md), an [inner model](TwistedStages.md)
at the parameter \(\nu\), full lattices, an admissible ambient character
and two [weight blocks](BlockRegularity.md) at a common level. The
outer block is regular at zero and the refined block is regular at
\(\nu\). The given isomorphism \(i\) of base spaces evaluates the
inner section at the identity on the compact picture.

The conclusion `StageOperators` extends each outer chamber to a refined
one and supplies a continuous linear map \(j\) of the corresponding
target spaces. For all sufficiently small shifts \(\ell\) the forward
operator followed by \(j\) agrees with the refined forward operator
after \(i\), up to a nonzero constant. The reverse direction uses \(i\)
after the outer operator and \(j\) before the refined one. Its constant
may differ. Both comparisons use the extension of \(\ell\) by orthogonal
projection, and the maps and constants are fixed throughout the germ.

This internal statement separates comparison of the standard integrals
from the passage to traces. It imposes no choice of test function.
