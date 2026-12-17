# Colength from a conductor exponent

`Langlands.Ngo.LinearSpringer.normalizationColength_of_spectral` derives
`NormalizationColengthStatement` from `SpectralOrderStatement` and
`SpectralNormalizationStatement` using the lemmas in
[DimensionLengthOfSpectral](DimensionLengthOfSpectral.md).

Let $O=k[[t]]$ for a field $k$. Suppose that $P\in O[x]$ is monic of positive
degree and separable over $k((t))$. Write $B=O[x]/(P)$ and $B^\flat$ for its
normalization. The normalization hypothesis makes $B^\flat$ a finite
$O$-module. The generic fibre description of $B$ lets us clear denominators
on a finite set of generators. This is `exists_conductor`, which gives an
exponent $N$ with $t^N B^\flat\subseteq B$.

The module $B^\flat/t^N B^\flat$ has finite length by
`isFiniteLength_truncatedNormalization`. Indeed it is finite over the
Artinian ring $O/(t^N)$. Its quotient by the image of $B$ is isomorphic to
$B^\flat/B$ via `normalizationQuotientEquiv`, so the latter also has finite
length (`isFiniteLength_normalizationQuotient`).

Finally `length_normalizationQuotient_eq_delta` restricts scalars along the
constant series map $k\to O$. Since the residue degree is one, this preserves
length. Over the field $k$, finite length equals dimension, giving Serre's
invariant $\delta=\dim_k(B^\flat/B)$ as in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.6.3, p. 46.
