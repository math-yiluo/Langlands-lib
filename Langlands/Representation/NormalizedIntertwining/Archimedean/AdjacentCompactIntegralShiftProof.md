# Proof of the adjacent integral shift comparison

The theorem `adjacentCompactIntegralShift` proves
`AdjacentCompactIntegralShiftStatement`. Fix the adjacent swap of slots `l`
and `l + 1` and two parameters `s` and `t` with the same difference
`s l - s (l + 1) = t l - t (l + 1)`. Assume that the induced maps at `s` and
at `t` are both given by the convergent intertwining integral for the chosen
Haar measure.

The proof reduces equality of the two induced vectors to
evaluation at each group element. It expands the changed input by
`changeExponents` and applies `adjacentCompactExponentShift` to move its weight
to the permuted target. The target weight is constant along the integration
variables, so `integral_const_mul` moves it outside the integral. The remaining
integral evaluates to the value of the original induced map.
