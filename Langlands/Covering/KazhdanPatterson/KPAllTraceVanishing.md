# Reduction to all admissible traces

`KPAllTraceVanishing` requires zero distribution character on the given test for every admissible representation, without an irreducibility, finite length or central character condition.

For an anti-genuine test, `KPGenuineTraceVanishing.all` deduces this from vanishing for the genuine irreducibles. A nonzero trace would be detected by an irreducible admissible subquotient by `IrreducibleTraceDetection`. Central translation of the test forces that subquotient to be genuine by `genuine_of_distribution_ne_zero`.

In positive rank, `KPTemperedTraceVanishing.all` extends the given Steinberg and local splitting data to all ranks by `exists_kpSteinbergFamily_extending`. Equality at the chosen rank allows the use of `KPTemperedTraceVanishing.genuineFamily` and then the preceding argument.

Consequently `kpKazhdanDensity_of_allTraceOrbital` reduces the four-way equivalence of `KPKazhdanDensityStatement` to showing that vanishing for **all** admissible representations implies vanishing of the good regular orbital integrals. It applies the reduction of `KPDensitySpectralReduction`, which already handles the coefficient action in the tempered hypothesis. The orbital implication is a hypothesis here.
