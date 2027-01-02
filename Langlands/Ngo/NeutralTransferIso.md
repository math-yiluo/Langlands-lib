# Neutral transfer at zero Lie colength

`Langlands.Ngo.NeutralTransferIsoStatement` is the isomorphism criterion
for the last comparison of neutral components in Ngô §8.5.8, printed p. 159.
Over a discrete valuation ring with fraction field $K$, let $f:G\to H$ be
a homomorphism of smooth affine group schemes. Take affine models $M,N$
of their relative identity components, with $N$ geometrically connected
over the base. Suppose $g:M\to N$ commutes with the two inclusions and
becomes an isomorphism over $K$. If the cokernel of the differential of
$f$ on integral Lie modules has length zero, then $g$ is an isomorphism.

The criterion combines two parts of the local calculation. The square in
`OrdinaryIntegralTransferStatement` supplies the neutral map extending the
matching torus isomorphism. A Lie colength calculation, as in
`Local.EndoscopicPicardStatement` for a split disc, measures the discrepancy
of the full models by the resultant order. The criterion accepts zero
colength on the original ring as a hypothesis. Comparing the disc
calculation to that ring is a separate step.
