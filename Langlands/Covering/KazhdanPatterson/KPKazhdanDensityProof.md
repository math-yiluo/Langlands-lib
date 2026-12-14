# Kazhdan density for the Kazhdan–Patterson covers

`Langlands.KazhdanPatterson.kpKazhdanDensity` proves `KPKazhdanDensityStatement`. For an anti-genuine Schwartz–Bruhat function on the specified cover, membership in the span of anti-genuine conjugation differences, vanishing of the good regular orbital integrals, vanishing of all genuine irreducible admissible characters, and vanishing of just the tempered characters in that family are equivalent.

The statement is Li, *La formule des traces pour les revêtements de groupes réductifs connexes II. Analyse harmonique locale*, [Théorème 5.8.10, pp. 854–856](https://archive.numdam.org/articles/10.24033/asens.2178/). Li uses Corollaire 5.8.9 for the implication from tempered characters to orbital integrals. The proof here derives that implication by passing through the finite-dimensional representations of a level Hecke algebra.

## Reduction to traces of all admissible representations

The starting point is `kpKazhdanDensity_of_allTraceOrbital`. Its geometric input `KPGeometricDensity` identifies the span of differences with the kernel of all good regular orbital integrals. Invariance gives one direction. For the converse, anti-genuineness forces orbital vanishing at the remaining regular lifts, and semisimple descent gives vanishing against invariant distributions. Projection onto the anti-genuine component recovers the required generators. Characters also kill conjugation differences, and the tempered family is a subfamily of the admissible irreducibles.

For the remaining implication, central translation of the test forces any irreducible with nonzero trace to be genuine. The reduction in `KPAllTraceVanishing` extends the given data to a family of covers and uses `KPGenuineTraceVanishing`. There the passage from tempered to genuine irreducible traces uses products of essentially square-integrable segment heads and induction on the distinguished quotients of such products. Detection of a nonzero admissible trace on an irreducible subquotient then gives vanishing on all admissible representations. It remains to deduce good regular orbital vanishing from this last condition.

## A separating level and its traces

The local lemma `traceZeroCorner_of_allTraceVanishing` proves `HasTraceZeroCorner μ f`. Positive rank lets us write the rank as $s+1$. The cover is second countable and unimodular, and the given Haar measure is right invariant and invariant under inversion.

At each compact open level $K$, `cover_uniformAdmissibility` bounds the ranks of the fixed spaces of smooth irreducibles by some $d$. Every simple Haar corner module occurs as such a fixed space, so `LevelCorner.simple_rank_bound` transfers the bound. `LevelCorner.exists_separatingLevel` chooses a level of bi-invariance of $f$ and realizes $f$ by an element $a$ of the level algebra. At this level matrices of sizes at most $d$ separate the algebra. Indeed, the image of an element killed by those matrices lies in the Jacobson radical of the corner, as does its product with its adjoint. This radical is nil by countable dimension over the uncountable algebraically closed field of complex numbers. A self-adjoint nilpotent in the corner is zero by positivity of convolution squares at the identity, so the original element is zero.

By `cover_isAdmissible_of_isIrreducible`, the smooth irreducibles realizing simple modules are admissible. Their characters at $f$ are traces on the fixed spaces. Thus `LevelCorner.simple_trace_zero` gives zero trace on every finite-dimensional simple corner module. Additivity along a composition series and the normalized algebra equivalence give `LevelCorner.matrix_trace_zero` in every matrix size, in particular through $d^2$.

## From level traces to individual orbits

The final application of `kpGoodRegularOrbitalVanishing_of_traceZeroCorner` uses three ingredients.

1. **Integer tests.** Matrix separation supplies a Capelli identity which passes to prime characteristic through the integral level algebra. If a weighted sum of coefficients were nonzero, prime reduction in `LevelHeckePrimeReduction` would preserve its nonvanishing while some $p^n$-th power of the reduced element vanishes in the additive cocentre. Fine finite samples and class functions pulled back by this power force the same weighted sum to vanish. Power contraction controls the subgroup indices in this calculation. With the Haar normalization restored, `MatrixSeparation.integral_eq_zero_of_contraction` gives $\int f(g)T(g)\,d\mu(g)=0$ for locally constant integer tests admitting class power lifts.
2. **Separation.** By `KPClassPowerLifts` the indicators of invariant clopen sets inside the good regular locus are such tests. Large prime powers are injective on the cover and preserve the locus. Good regular points admit invariant clopen neighborhoods projecting injectively, and characteristic polynomial coefficients distinguish the projected regular classes. Compactness then separates the two powered parts of any compact sample region.
3. **Localization.** `ClassCutoffDetection` considers the subspace of tests integrating to zero over all sufficiently small invariant clopen neighborhoods of the class. It contains conjugation differences and functions vanishing on the class, and misses a compact open indicator by positivity. A nonzero functional annihilating the subspace therefore spans the invariant distributions supported on that closed class. For each compatible quotient measure the orbital distribution belongs to this space, by right invariance and the orbit formula. Consequently every required orbital integral of $f$ is zero.

This proves the last implication for the measures and representation universes in the statement.
