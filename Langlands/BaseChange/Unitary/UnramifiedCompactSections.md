# Compact sections

Sections with prescribed values on the hyperspecial group.

`CompactSections.nonarch` transports a basis of open subgroups from the group of rational points using van Dantzig's theorem and the homeomorphism of the model. The projection property of `UnramifiedHyperspecialChamber` combines with the Borel Iwasawa decomposition to give `BorelData.IsIwasawa`. This allows the use of `PrincipalSeriesSphericalVector` to obtain a normalized spherical vector.

To extend a section of the principal series induced from \(χ\) to one induced from \(ψ\), multiply it by the Iwasawa function for \(ψ/χ\). This is one on the level and changes the covariance by the required ratio. Intersect the right stabilizer with the level to preserve smoothness. Conversely all sections with the same restriction to the level have a common open stabilizer by the same intersection argument and `principalSeries_eq_of_eval_level`. This uniqueness also identifies standard spherical vectors with sections constantly one on the level.

These are deductions in the compact realization of unramified principal series used in Casselman, *The unramified principal series of p-adic groups I*, §§1 and 3, printed pp. 391–393 and 397.
