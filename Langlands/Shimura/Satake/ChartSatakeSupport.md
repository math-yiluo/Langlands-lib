# Support of the Satake transforms of chart double cosets

For a chart of positive rank at a place unramified in `K`, `cartanPolynomial c hp hn Ω μ`
is the unnormalized Satake transform of the indicator of the chart double coset represented
by `c.cocharPoint μ`. It belongs to the image of the transform, and its coefficient at `μ`
is nonzero over a field of characteristic zero.

`cartanPolynomial_subsets` applies the principal-minor estimates of `ChartTriangular` to a
coset contributing to a nonzero coefficient at `l`. It gives equality of the multiplier
exponents and of the totals at each place, along with a lower bound for each subset sum
of `l` by the least sum of the same number of entries of `μ` at that place. In particular,
`cartanPolynomial_entry_ge` bounds each entry below by the minimum for `μ`.

For `constantCocharacter E K p n d`, all entries are `d` and the multiplier exponent is
`2d`. The singleton bounds and equal totals force each cocharacter in the support to
equal this cocharacter. The transform is therefore a nonzero scalar times its monomial,
so `single_constantCocharacter_mem` puts the monomial itself in the image.

`cartanPolynomial_sign_counts` considers `μ` of multiplier exponent zero with entries
in `{-1, 0, 1}`. The singleton bounds give a lower bound of `-1` for the entries of
`l`. The involution relation gives the upper bound `1`. Applying the subset bound to the
negative positions of `l` bounds their number by the negative count for `μ`. Equality of
the totals then gives the corresponding bound for the positive count at each place.

These are consequences of the support triangularity used in Cartier, *Representations
of p-adic groups: a survey*, Corvallis I (1979), §4.2 (printed p. 148), source
`cartier-1979-representations-padic-groups`. The all-subset formulation comes from the
principal minors of the upper triangular Iwasawa factor.
