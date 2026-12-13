# Compact derivatives of distribution orbits

The right compact orbit span of a compact-finite distribution is stable
under right multiplication by each `invariantTestDerivative` for a compact
Lie algebra element. Hence it is stable under right multiplication by the
compact Casimir, the sum of the corresponding squares.

To prove stability, `operatorTestPairing` embeds endomorphisms of the smooth
test space into a space of scalar functions of pairs of tests by
\[
 b\longmapsto ((p,f)\longmapsto \langle p,bf\rangle_{L^2}).
\]
The embedding is injective by positivity of the norm and injectivity of the
test inclusion in $L^2$. The image of the right orbit span is closed for
pointwise convergence by its finite dimensionality in `CompactDistributionOrbit`.
Every $b$ in that span still belongs to the distribution algebra. For each
$p$, `CasimirDistributionPairing` expresses the entry as the pairing of
`distributionDualTest` for $b$ and the conjugate of $p$ with $f$.
Applying `hasDerivAt_inner_compactExpTranslate` thus differentiates the
entry along compact right multiplication. The difference quotients belong
to the closed span, so their limit gives the claimed stability.
