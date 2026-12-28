# Reduction of the two logarithmic estimates to the orbital bound

`discriminantIntegrabilityReduction` proves
[`DiscriminantIntegrabilityReductionStatement`](DiscriminantIntegrabilityReduction.md).
It takes the [bound on normalized orbital integrals for a fixed centralizer torus](OrbitalBound.md)
as a hypothesis. For a field and group in the statement, fix any natural number \(n\).

* [`cartanLogIntegrable`](CartanLogIntegrability.md) gives the Cartan estimate
  directly, by integrating a small negative power of a polynomial in Cartan coordinates.
* [`DiscriminantIntegrability.ambient`](DiscriminantIntegrabilityAmbient.md) applies
  that estimate and the orbital bound to Weyl integrals of truncated multipliers.
  The resulting uniform bound gives the ambient estimate.

The same Cartan theorem supplies the second conjunct of
[`DiscriminantIntegrabilityStatement`](DiscriminantIntegrability.md) independently
of the orbital hypothesis. Both conclusions quantify over arbitrary additive Haar
measures and use the weight extended by zero off the regular semisimple locus,
including at exponent zero.
