# Scalar factors between residual intervals of `GL_n`

The module works in the namespace `Langlands.Global.GeneralLinearResidual`.
It gives the finite product and cardinality calculations used in
Mœglin–Waldspurger, §III.2.

## Telescoping products

The positions of two reversed intervals under a permutation are written `u i`
and `v j`, for `i < m` and `j < n`. A permutation increasing on each interval
gives strictly decreasing `u` and `v` after the reversals. The factor
`interIntervalFactor` multiplies over the pairs with `v j < u i`. If `z` is the
difference of the first coordinates of the two intervals, the parameter
difference at `(i, j)` is `z + j - i`, since consecutive coordinates decrease
by one. Thus `L t` represents the pair factor at `z + t` and a pair contributes
the ratio `L (j - i) / L (j - i + 1)`. The calculation holds in a commutative
group, for instance using nonzero pair-factor values where all the factors are
regular and nonzero.

`interIntervalFactor_eq_rows` identifies each row's indices with the suffix
starting at `a i` and telescopes to `L (a i - i) / L (n - i)`. This is the row
formula (3) on p. 652. `interIntervalFactor_eq_columns` uses the prefix of
length `b j` in each column and telescopes to
`L (j - b j + 1) / L (j + 1)`, the column formula (4). The full product can
be computed in either order. The endpoint formulas give the identity for an
empty row or column.

## Counting coordinate differences

On a shared integral translate of the exponent lattice, represent the
segments by integer intervals `[a, b]` and `[c, d]`. For each integer `t`,
projection to the first coordinate bijects the pairs with difference `t` with
`[a, b] ∩ [c + t, d + t]`. Passing from `t = 0` to `t = 1` adds the endpoint
`d + 1` and drops `c` in the shifted second interval. Therefore the difference
of pair counts is the indicator that `d + 1` lies in the first interval minus
the indicator for `c`. In particular a positive difference is exactly one
and occurs precisely when `c < a ≤ d + 1 ≤ b`. This is the orientation of
linked segments that gives one excess pole factor in the comparison of
`J₁` with `J₀` on p. 656.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section III.2, pp. 652–653 and 655–656 (PDF pp. 49–50 and 52–53).
