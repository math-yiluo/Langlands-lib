# The uniform Jacquet module of the strong socle of a cuspidal induction

Let `σ` be a central cover of `GL_{md}(F)` by `μ_n(F)` over a nonarchimedean
local field with `n` nonzero in `F` and an open local splitting. Let `A` be an
irreducible cuspidal representation of the uniform covered Levi `M̃_I` with `m`
blocks of size `d`, let `P` be its normalized induction to the whole cover, and
let `Z` be the strong socle of `P` (`IsIrreducibleSocle`).

`kpUniformSocle_jacquet_nonempty_equiv` proves that the normalized Jacquet
module of `Z` along `M̃_I` is equivalent to `A`, under the following
hypotheses.

* An element `z` of `M̃_I` commutes with `M̃_I` and acts on each word
  `kpUniformWord A e` by `f e`, with `f` injective on block permutations.
* For each adjacent pair `k, k + 1`, an element `y k` of `M̃_I` commutes with the
  merged Levi `M̃_J` and acts on `kpUniformWord A e` by `gk k e`. These scalars
  satisfy `gk k (e * s_k) = gk k e`, and `gk k e = gk k e'` forces `e' = e` or
  `e' = e * s_k`.
* The relative induction of `A` to each adjacent merge is reducible.

The Jacquet module of `P` along `M̃_I` has the filtration
`kpUniformSelfJacquetFullFiltration` with one irreducible grade
`kpUniformWord A e` for each block ordering `e`. `z` separates these grades.
The Jacquet module of `Z` maps injectively into it, and it is nonzero because
`A` is a quotient of it (`kpLeviJacquet_hasInducingQuotient`). A word occurs in
the image exactly when it embeds in the Jacquet module of `Z`
(`eigenSubrep_le_range_of_eigenvector`). The set of occurring words is closed
under correcting adjacent descents (`kpUniformWord_occurs_of_adjacent_descent`)
and contains no adjacent transposition
(`kpUniformSocle_not_occurs_adjacentSwap`). By
`equivOfAscendingJacquetSupport`, the image is the eigenspace of the identity
word, which is `A` by `kpUniformWordOneIso`. This is the full-word assertion
for `Z(Δ)` in Kaplan, Lapid and Zou, Proposition 7.2, at the level of covered
standard Levis, following the argument of Lapid and Mínguez, Appendix A.
