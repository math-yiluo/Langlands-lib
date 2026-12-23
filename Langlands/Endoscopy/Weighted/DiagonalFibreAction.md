# Commuting actions on the marked fibres

On a split diagonal chart, consider its $K$-points $o$ over parameter
zero. This set is finite since the images of the finitely many $z_i$
determine $o$ and lie in the finite field $K$. Write $\rho$ for the
semilinear transport and $d$ for the deck action on the coordinate ring.
Then `conjugate` and `translate` are, respectively,
$$
  \sigma o=\sigma\circ o\circ\rho(\sigma^{-1}),\qquad
  o\xi=o\circ d(\xi).
$$
Both give points on the same fibre, since the two transports preserve
the parameter. The first is a left action and the second is a right
action. They commute by `transport_deck`. For positive exponent the
right action is free by the split-chart freeness theorem `deck_free`.

For positive exponent, `conjugate_atOrder` and `translate_atOrder` apply
the transport calculation in `DiagonalBranch`. Evaluating a coefficient
of a descended function at $\sigma o$ applies $\sigma$ to its value at
$o$, while evaluating at $o\xi$ acts by $d(\xi)$ on the function first.
The marked point satisfies $\operatorname{Fr}(o)=o\xi$ for its
prescribed multiplier $\xi$, by the constant-point calculation in
`DiagonalFibres` applied after inverse transport.
