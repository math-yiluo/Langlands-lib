# Row powers in the complex rank-one integral

`ComplexRankOneRowIntegralStatement`, proved by
`integral_swapRadial_mul_chartCompact_row_pow`, integrates a power of an entry of
`chartCompact z * g` against the radial weight `swapRadial u z` for `Re u > 0`.
It yields the same power of the opposite row entry of `g`, multiplied by
`π / (u + m/2)`. The upper row of the chart contributes a factor `(-1)^m`.
The measure in this formula is Lebesgue measure on `ℂ`.

The binomial expansion gives moments of either powers of `z` or powers of its
conjugate. Their integrability follows from the total degree bound `m`.
`ComplexRankOneMoments.moment_eq_zero_of_ne` eliminates every positive degree
by its angular character. The diagonal moment at degree zero gives the stated
factor by the Gamma recurrence. The sign follows from the entry `-1` in
`ComplexUnitary.chartCompact_val`.

This identity is derived from the chart and its moment formulas. It computes
the compact integral that enters the adjacent inverse relation for normalized
intertwiners.
