# Detecting regular orbits with complex linear powers

For a complex place write $e$ for `linearModel` and $h_n$ for `radialHeight`.
`detectionBound` at $x$ is the maximum of $h_n(e(1))$ and $h_n(e(x))$.
`exists_detection_radius` chooses a single strict upper bound for these
values on any prescribed compact set, using continuity on invertible matrices.

For a nonzero degree $n$, `linearPower_nonneg` shows that every linear power
is real and nonnegative. If the radius strictly exceeds the detection bound at
$x$, `linearPower_pos` gives strict positivity of the real part at $x$ for
every power. The first factor is positive at both $1$ and $x$ by the cutoff
formula. For the induction step, the integrand
$f(y)f^{*j}(y^{-1}x)$ is continuous, integrable and nonnegative, and is
strictly positive at $y=1$. Haar measure gives positive mass to every
nonempty open set. The two induction arguments are given for general
continuous compactly supported tests in `powers_nonneg` and `powers_pos`.

For regular semisimple $x$, `linearPower_orbital_pos` applies the same
positivity argument to the orbital integral, now using the identity coset.
The quotient measure is assumed finite on compact sets and positive on
nonempty open sets. The orbit function has compact support by
`hasCompactSupport_regularSemisimpleOrbitFunction`, so its continuity
ensures integrability. The conclusion is strict positivity of the real
part of the ordinary orbital integral for every index.
