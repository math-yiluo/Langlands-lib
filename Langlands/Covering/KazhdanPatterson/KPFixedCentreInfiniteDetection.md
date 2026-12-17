# From an infinite source trace to an adelic witness

`HasKPInfiniteSourceTrace` asks for a smooth compact kernel realized by the specified infinite factors and having nonzero trace on the infinite representation of `kpLinearFactors S`. Here $S$ is a cuspidal realization with trivial split centre.

`HasKPInfiniteSourceTrace.adelic` gives `HasKPAdelicSourceTrace` in the adelic group scheme coordinates with Haar measure for any finite set containing the bad places of `kpLinearFactors S`.

The proof uses `CharacterSeparation.exists_distribution_ne_zero` to choose a Schwartz–Bruhat test with nonzero character on each irreducible admissible finite factor. The omitted factors have a spherical line. Thus `kpLinearFactors_trace` computes the compressed trace as the positive normalization times the given nonzero infinite trace times a finite product of nonzero character values. The trace class property comes from `kpLinearRestrictedAction_traceClass` and the compression theorem `kpLinearCompression_hasSum`.

The inclusion of the cuspidal closure is a linear isometry and commutes with the vector integral. Projecting back identifies the compression with the integral of the restricted action. Finally `RealizesKPSourceKernel.restricted` writes the test as a source tensor, and the adelic homeomorphism is surjective. This deduction leaves the choice of a detecting infinite kernel as a hypothesis.
