# The adjoint action at half a period

`RealReductiveGroup.exists_halfPeriod_rank` relates the dimension of the moving
space of the adjoint involution at `exp Y` to the sign of the exponential of
`ρ(2Y)` when `exp(2Y) = 1`. This is a calculation from the compact Cartan root
decomposition and the half sum in `HarishChandraParameter` (Knapp 1986,
(9.49), printed p. 310, for the chamber convention).

Factor a real linear operator through its range. Tensoring that factorization
with ℂ preserves the surjection and, by flatness, the injection. This identifies
the complex rank with the real rank. On the complex Lie algebra, the operator
`Ad(exp Y) − 1` is scalar on each weight space by `CartanRootAction`. Its range
is the independent sum of the spaces for which `exp(α(Y)) ≠ 1`. Each contributes
one dimension by `CartanRootSpaceDimension`. The zero weight contributes none.

Every root is analytically integral by `CompactCartanIntegralShift`, so its
exponential at `Y` squares to one. The moving roots occur in opposite pairs
with exactly one member positive. Writing `n` for the number of positive
moving roots gives rank `2n`. The exponential of `ρ(2Y)` is the product over
positive roots of `exp(α(Y))`, with just those `n` factors equal to `−1`.
