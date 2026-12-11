# Proof of `UnramifiedSimilitudePrincipalSeriesJacquet`

`unramifiedSimilitudePrincipalSeriesJacquet` proves
`UnramifiedSimilitudePrincipalSeriesJacquet D` for every unramified similitude datum
`D : UnramifiedSimilitudeDatum F n` over a characteristic-zero nonarchimedean local field `F`
with `n ≠ 0`. The Jacquet module of the normalized induction of an unramified character from
the principal-series Borel has a filtration with one graded line of character `δ_B^{1/2} χ^w`
for each Weyl label. This holds over the base group `D.base`, over the upper group `D.upper`,
and over every standard Levi of each.

## Proof

The four conjuncts are `SimilitudeModel.principalSeriesBorel_jacquetStatement` and
`SimilitudeModel.standardLeviPrincipalSeriesBorel_jacquetStatement` (module
`SimilitudeJacquet`) for the similitude models `D.base` over `F` and `D.upper` over the étale
algebra `L = D.extension.L`. Their hypothesis that `2` is a unit holds in `F` because `F` has
characteristic zero, and in `L` as the image of `2 ∈ F` under `algebraMap F L`.

## Source

Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §2, p. 395: the filtration of `I(χ)` by the Bruhat cells and the
one-dimensionality of the graded pieces of its Jacquet module (Casselman's notes on admissible
representations, §6.3 and Theorem 6.3.5).
