# Complex-place isolation by large weight twists

The theorem `Langlands.LocalFactor.Archimedean.complexWeightTwistIsolation` proves
[`ComplexWeightTwistIsolationStatement`](ComplexWeightTwistIsolationStatement.md).
Equality of the sums of meromorphic orders for the available twists recovers
the two exponent multisets at the designated place `v`.

## Orders of the local quotients

Write `R = gammaComplex.denominator` for the entire reciprocal of `Γ_ℂ`.
The proof combines `Complex.Gammaℂ_add_one` with `gammaComplex_isPole` at zero
to obtain `R(z) = (z / (2π)) * R(z + 1)` at every `z`. Away from the
nonpositive integers, `gammaComplex_isPole` gives `R(z) ≠ 0` and hence order
zero. At zero, the coordinate factor has order one and `R(1)` has order
zero. At each negative integer, the coordinate factor has order zero, so
induction using translation by one gives order one. Thus the order of `R`
at `z` is the indicator that `z = −n` for some `n : ℕ`.

For a list `L` of complex numbers, let `P_L(t)` count its entries `a` with
`a − t = −n` for some `n : ℕ`, retaining repeated entries. The Lean definition
`translatedPoleCount` sums the indicators in `ℤ`. If a character `d` has
exponents `x = d.zExponent`, `y = d.zBarExponent`, and `μ` has exponent zero
and weight `k` with `d.weight + k ≥ 0`, the twisted reciprocal L-factor has
argument `s + x + k/2`. The corresponding factor for the inverse characters
at `1 − s` has argument `1 − s − y + k/2`.
For a list of characters, let `X` be its list of `x` and `Y` its list of `−y`.
The order of `complexTwistGammaQuotient` at `s` is the image in `WithTop ℤ` of

`P_X(−s − k/2) − P_Y(s − 1 − k/2)`.

The order formula uses the singleton pair L-factor, additivity of order in
the product of reciprocal factors, invariance of order under `s ↦ 1 − s`,
and subtraction of orders for the quotient.

## Isolating the designated place

Choose `C ≥ 0` so that `Re x ≥ −C` and `Re y ≤ C` for all characters in both
families. Such a bound exists because there are finitely many places and
each list is finite. Given a complex argument `t`, choose an available twist
with weight `k` at `v` satisfying `k/2 > C + |Re t|`. Every character has
weight `Re x − Re y ≥ −2C`, and all twisting weights are at least `k`, so
the order formula applies at every place.

At any other place the twisting weight is at least `2k`. Throughout the strip
`C − k < Re s < 1 − C + k`, both arguments of its translated counts have
real part less than `−C`. Each entry of `X` and `Y` has real part at least
`−C`, so both counts vanish there. The points `s = −t − k/2` and
`s = 1 + t + k/2` lie in this strip. At the first point, the argument for
`X` at `v` is `t` and the count for `Y` vanishes. At the second, the argument
for `Y` at `v` is `t` and the count for `X` vanishes. Equality of the order
sums at these points gives equality of the two families' `X` counts and
equality of their `Y` counts at `t`. The twist can be chosen for each `t`.

## Recovering multiplicities

An entry with `a − t = −n` for `n ≥ 1` contributes to both `P_L(t)` and
`P_L(t − 1)`, and every contribution to `P_L(t − 1)` arises this way. The
difference `P_L(t) − P_L(t − 1)` therefore counts the entries with `a = t`.
Applying `List.perm_iff_count` gives the permutation conclusions for `X`
and `Y`. Mapping negation over the latter gives the permutation conclusion
for the `z̄` exponents.

The divisor argument implements the strategy in the paired statement and
the [restricted cyclic transfer route](../../../notes/harris/restricted-cyclic-inputs-route.md),
items 4 and 6 of the complex-place comparison.
