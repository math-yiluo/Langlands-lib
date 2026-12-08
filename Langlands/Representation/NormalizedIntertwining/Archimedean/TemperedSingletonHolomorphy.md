# Tempered holomorphy and nonvanishing for singleton blocks

`TemperedSingletonHolomorphyFor S` is the closed-cone assertion for a parameter
system `S` over an `RCLike` field with a `MeasurableSpace` structure. For each
additive character parameter `a : Fˣ`, family of irreducible admissible tempered
blocks of size one, permutation \(\sigma\), and parameter \(s\) with
\(\operatorname{Re}(s_i-s_j)\geq 0\) on the inversions of \(\sigma\), a regular
normalized presentation exists and every regular normalized value is nonzero.
This is the restriction of the archimedean assertion to singleton shapes.
[Mœglin–Waldspurger, §I.1 (2), pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)

`realTemperedSingletonHolomorphyFor_of_cocycle` and
`complexTemperedSingletonHolomorphyFor_of_cocycle` prove this assertion for their
respective fields under `NormalizedCocycleFor`. Each proof uses the corresponding
adjacent-swap result and the strict-cone presentations from `TemperedSingletonStrict`.
The strict cone has a point where the presentation is regular and the numerator
of the normalizing factor is nonzero. Normalization there supplies a meromorphic
normalized presentation for each permutation. The cocycle then allows composition
at regular points. The inversion-count induction in `TemperedAdjacentReduction`
gives holomorphy for every reordering of the singleton family on its closed cone.

On the strict cone, the denominator of the normalizing factor is nonzero. The
cleared comparison in `TemperedStrictTransfer` transfers nonvanishing of the
unnormalized value to every regular normalized value. On the equal-inversion
locus the inverse permutation also has a regular value, and the cocycle gives
injectivity by composition with that inverse value. This supplies the two
factors of the longest operator in `TemperedStrictEqualReduction`. The reduction
in `TemperedNonvanishingReduction` gives nonvanishing for the original permutation.
