# Asymptotic coefficients and simultaneous interpolation

`Scale l J` is an internal device for extracting coefficients of
orbital expansions. Its terms are eventually nonzero complex functions
along a filter `l`. For `i < j` the ratio of term `j` to term `i`
tends to zero. For a finite linearly ordered index type with a greatest
element, `s.Expands f a` means

$$
\frac{f(t)-\sum_{j\in J}s_j(t)a_j}{s_{\max J}(t)}\longrightarrow 0.
$$

`Expands.const_mul`, `Expands.sum` and `Expands.sub` express the
linearity of such expansions. On a nontrivial filter the coefficients
are unique. Indeed, subtract two expansions. If a coefficient of
the zero function were nonzero, take its least such index `k`.
Dividing the sum by term `k` gives limit zero by `Expands.zero`,
since the remainder is negligible even relative to the smallest term.
The earlier coefficients vanish, the later terms have limiting ratio
zero, and the term at `k` gives its nonzero coefficient. Uniqueness of
limits rules this out.

`Scale.interpolates` starts with an evaluation `F x t` admitting a
common scale for all samples `x`, with coefficients `A x j` and
pointwise remainders. Suppose each family `F · t` can be interpolated
on finite sets by the rows of `E`. Every finite linear relation among
the row vectors then gives an identically zero function of `t` on
applying it to `F`. Its coefficients vanish by the preceding argument.
The relation criterion `Interpolates.iff_relations` gives simultaneous
interpolation of each family `A · j`.

`Scale.interpolates_rows` specializes this to sampling a single row
at each parameter. No uniform control in the tests is required. The
result assumes the expansions and does not assert that a particular
singular orbital integral occurs as a coefficient.
