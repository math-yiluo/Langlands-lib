# The common rank-one orbital functional for multiplier tests

`scalarReferenceEquiv` identifies the ordinary centralizer of a rank-one matrix with the base units. Its pushforward `scalarReferenceMeasure` takes the centralizer measure of a field orbit to a two-sided Haar measure on base units.

`evaluates_baseMultiplier` transports that field orbit to the ordinary scalar orbit. The integral general linear level corresponds to the integral units, so the normalized ambient Haar is transported as well. The resulting double coset integrals are the rank-one spherical orbital functional on `scalarSphericalTest`.

For an upper scalar with the given norm, `evaluates_upperMultiplier` uses the rank-one cyclic matrix norm identity with the identity conjugator. The Library's `exists_etaleOrbit` supplies a single orbit measure comparing all concordant tests. In scalar coordinates its centralizer image is the scalar extension of `scalarReferenceMeasure`. The spherical tensor formula and concordance of the transferred multiplier test give the same functional on `transferredMultiplierTest`. For a scalar outside the norm image, `scalarOrbital_transferred_eq_zero` follows from the vanishing clause of concordance.
