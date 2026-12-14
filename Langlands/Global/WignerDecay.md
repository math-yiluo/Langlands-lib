# Decay of tests from joint Wigner decay

`HasTestDecay` expresses uniform decay of a family of complex functions on
$E\times H$, rapid in the normed coordinate $E$ and supported in a common
compact set in $H$. `HasWignerDecay` imposes these bounds jointly in the two
variables of their Wigner transforms, so the real norm is the maximum of
the two norms. `HasWignerDecay.transport` is the pullback estimate from
`SplitRapidDecay` on this product. It allows a family of changes of the two
arguments with uniformly bounded inverse growth in the normed coordinates
and uniform control of inverse images of compact sets in the other coordinates.

Suppose $E$ is a finite dimensional real normed space and $H$ a topological
additive group with a continuous map $r$ satisfying $r(x+x)=x$. Use a
jointly measurable biadditive pairing and an s-finite right invariant measure
on the product with `HasSplitMajorants`. For a family of integrable measurable
tests with `HasWignerDecay`, `HasWignerDecay.transform` gives `HasTestDecay`
for the Fourier transforms. It applies `HasSplitDecay.of_marginal` to the
frequency estimate of `PhaseWignerMarginal` at $-2y$. The joint bound pulls
back to the required slices since $\|y\|\le\|2y\|$ on $E$ and negation
followed by $r$ recovers the finite coordinate from its negative double.

For a symmetric pairing, with left and negation invariance as well, assume
the transforms are measurable and integrable and inversion holds on each
test. `HasWignerDecay.original` applies the position estimate in the same
way at $2x$, giving `HasTestDecay` for the original family. This last
step requires only the continuous left inverse to doubling on $H$ for
the compact support argument.
