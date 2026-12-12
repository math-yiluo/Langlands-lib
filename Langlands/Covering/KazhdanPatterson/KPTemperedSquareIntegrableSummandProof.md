# Tempered genuine representations as direct summands

`Langlands.KazhdanPatterson.kpTemperedSquareIntegrableSummand` proves the existence assertion of Zou, *Local metaplectic correspondence and applications*, Lemma 3.19, in the form `KPTemperedSquareIntegrableSummandStatement`. It concerns positive rank over a nonarchimedean local field of characteristic zero with a primitive root of the given degree, with the Steinberg data and either Hilbert symbol convention of the statement. The conclusion includes actual genuine morphisms giving a splitting. It makes no assertion of uniqueness.

## Choice of inducing data

Temperedness for Haar measure on the central quotient gives a unitary central character. Among shapes for which the normalized Jacquet module has an irreducible quotient satisfying the block scalar tests, choose one of maximal length (`KPTemperedMaximal`). The one-block shape supplies a starting point. On this maximal shape the quotient is admissible by covered Levi admissibility. Use the Steinberg block map and the decomposition of irreducible admissible genuine representations of a covered Levi to write it as a metaplectic tensor product. The block tests imply unitary central characters on all factors (`KPTemperedBlockCenter`).

## Why the factors are square-integrable

`KPTemperedRay` and `KPTemperedJacquet` use tempered matrix coefficients to bound eigenvalues on weakly contracting elements of normalized Jacquet modules. `KPTemperedSpectra` extracts an eigenvalue of norm at least one from a failure of strictness at a maximal cut. `KPTemperedPower` transports that eigenvalue from one tensor factor to the relative Jacquet module. The power comparison uses the diagonal formula for the cocycles, skew symmetry of the Hilbert symbol and the description of its radical.

The relative module is a quotient of the finer Jacquet module. The weak contraction bound forces the eigenvalue to have norm one and one can pass to an irreducible quotient retaining this scalar (`KPTemperedRefinement`). `KPTemperedUnitLift` and `KPTemperedSplit` combine the new scalar with the old block tests to obtain unit scalars on both new blocks and every unchanged block. This contradicts maximality. Thus every factor has strict maximal Jacquet spectra. Covered Casselman sufficiency gives square-integrability modulo the centre for each Haar measure.

## Splitting

Pullback to the whole Levi gives admissibility of each factor. The same strict spectra and unitary characters give unitarizability. The metaplectic tensor product and its normalized induction are admissible and unitarizable, so the induction is semisimple. The original Jacquet quotient map is nonzero and Frobenius reciprocity gives a nonzero intertwiner into the induction. Irreducibility makes it injective. An invariant complement to its image supplies an intertwining left inverse. Both maps lift to the full subcategory of genuine smooth representations, where their composite is the identity.
