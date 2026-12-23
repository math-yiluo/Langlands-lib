# Spherical restriction of an adelic Levi summand

`HasLeviFixed` means that the fixed space for the intersection of the local covered Levi with the tame lift is nonzero in the restricted representation. `HasSphericalLeviModel` asks for a genuine irreducible admissible smooth model as in `HasUnitaryLocalModel` with a one-dimensional fixed space for this intersection.

`LeviSummand.sphericalModels` is an internal consequence of the scalar identities for a genuine discrete summand, under Mezo's first assumption, ambient rank greater than one and a nonempty family of positive block sizes. It proves existence of such models at almost every tame finite place.

* To prove `twistedLeviEmbedding_factor`, decompose an adelic element into a local commutant element and a local factor. The latter has the prescribed matrix coordinate. The vanishing of off-block entries passes to that coordinate, so the factor belongs to the covered Levi, as does the complementary element.
* To prove `eventually_leviFixed`, choose a nonzero Hilbert vector. By continuity the elements moving it by less than half its norm contain a neighborhood of the identity. Almost all lifted levels are inside the corresponding ambient neighborhood. Transport through `traceLocalEquiv` and restriction to the Levi give the small displacement estimate, hence a nonzero fixed vector.
* The tame Levi level is compact open by closedness of the Levi and compactness of the integral lift. Apply `exists_sphericalModel` using the local coefficient identity and admissibility of smooth irreducibles on the covered Levi. The hypotheses on the quotient summand follow from invariance of the measure, genuineness, irreducibility, continuity, and `LeviSummand.leviScalars`.
