# Mellin transform of the angular average in the complex compact chart

The compact matrix `chartCompact z` has bottom row `[1,z]` divided by its
norm. For `z = r exp(iθ)` with `r > 0`, the change of variable
`t = (1 + r²)^(-1/2)` gives the row `[t, sqrt(1 - t²) exp(iθ)]`.
`polarCompact` extends the row to all real `t` by using `sin (arcsin t)`
and `cos (arcsin t)` for its real factors. The squared row norm is one.

For a continuous amplitude `F` on the unitary group with values in a
complex normed space, the weighted kernel is strongly measurable and has
integrable norm on `Re(u) > 0`. The proof bounds `F` by compactness and uses
the constant monomial case of the integrability bound in `ComplexRankOneMoments`.

The formula uses Mathlib's total integrals, whose values are zero for an
incomplete codomain. For a complex Banach space, polar coordinates and
Fubini express the Bochner integral of the weighted kernel as the radial
integral of the unnormalized angular average of `F (polarCompact (t, θ))`
over `-π < θ < π`. The radial substitution of `ComplexRadialMellin` identifies
this value with the truncated Mellin transform of that average at `2u`.
