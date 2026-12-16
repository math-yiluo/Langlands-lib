# Truncations of the normalization of the spectral order

The module `Langlands.Ngo.LinearSpringer.TruncatedNormalization` uses the
namespace `Langlands.Ngo.LinearSpringer` and the spectral order of
`Langlands.Ngo.LinearSpringer.SpectralOrder`. For a field \(K\) and a
polynomial \(P\) over \(\mathcal O=K[[t]]\), \(B\) is `B P`
\(=\mathcal O[x]/(P)\) and \(B^\flat\) is `normalization P`, the integral
closure of \(\mathcal O\) in \(E=K((t))[x]/(P)\). The definitions serve the
computation of the dimension of the local Picard group in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§3.6.3, printed p. 46.

## Definitions

- `powerIdeal P N` is the ideal \(t^NB^\flat\) of \(B^\flat\), spanned by the
  image of \(t^N\) under `algebraMap (PowerSeries K) (normalization P)`. For
  \(N=0\) it is the unit ideal.
- `truncatedNormalization P N` is the quotient ring \(B^\flat/t^NB^\flat\), an
  algebra over \(\mathcal O\).
- `truncatedOrder P hP N`, for `hP : P.Monic`, is the image of \(B\) in
  \(B^\flat/t^NB^\flat\): the range of `orderToNormalization P hP` followed by
  the quotient map `Ideal.Quotient.mkₐ`, as an \(\mathcal O\)-subalgebra.

## Use

When \(t^NB^\flat\subseteq B\), the ideal \(t^NB^\flat\) of \(B^\flat\) lies in the
conductor of \(B\) in \(B^\flat\), and the image of \(B\) in
\(B^\flat/t^NB^\flat\) is \(B/t^NB^\flat\). The quotients are then finite
\(K\)-algebras, and the groups \((B^\flat)^\times\) and \(B^\times\) are
compared through their unit groups, which is the usual computation of the
local Picard group of a curve singularity.
`Langlands.Ngo.LinearSpringer.DimensionLengthStatement` states the resulting
comparison.
