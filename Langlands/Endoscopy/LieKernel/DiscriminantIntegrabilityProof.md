# Integrability on the Lie algebra and its Cartans

`discriminantIntegrability` proves the [two estimates for the logarithmic
weight](DiscriminantIntegrability.md) by applying
[`discriminantIntegrabilityReduction`](DiscriminantIntegrabilityReductionProof.md)
to [`orbitalBound`](OrbitalBoundProof.md), Harish-Chandra's bound on a fixed Cartan.

The [Cartan estimate](CartanLogIntegrability.md) comes from local integrability
of a small negative power of a nonzero polynomial. For the
[ambient estimate](DiscriminantIntegrabilityAmbient.md), Weyl integration
supplies a factor of $|D|^{1/2}$ alongside the normalized orbital integral.
It cancels the denominator of the ambient weight on the regular semisimple
locus. The orbital bound and compact support on each Cartan then give a
uniform bound for the truncated integrals in terms of Cartan integrals of
the logarithmic weight alone. Passing to the limit gives the first estimate.

Both conclusions hold for every additive Haar measure and every integer
$n\ge 0$. The weight is set to zero off the regular semisimple locus even
when $n=0$.
