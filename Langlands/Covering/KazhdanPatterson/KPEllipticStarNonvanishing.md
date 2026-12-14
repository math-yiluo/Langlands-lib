# Nonvanishing of the elliptic star sum before lifting

`KPEllipticStarNonvanishingStatement` concerns an irreducible admissible
essentially square-integrable representation of $\mathrm{GL}_r(F)$ in
positive rank over a characteristic-zero nonarchimedean local field. Assume
its scalar character is trivial on the $n$th roots of unity, the field
contains a primitive $n$th root, the pairing is Hilbert or inverse Hilbert,
and the twisted cocycle has the prescribed torus formula. For a faithful
coefficient character $\varepsilon$, there exists a regular elliptic $x$
with $x^n$ regular elliptic and linear character values $b(t)$ at the roots
such that
$$
\sum_{t^n=x^n}\Delta(t)b(t)\varepsilon(x^*/t^*)\ne 0.
$$
This is the sum in the character lift formula, obtained entirely from
linear character values and the corrected star map.

`kp_exists_nonzero_elliptic_power` applies `ellipticDiscreteTraceSeparation`
with the empty comparison family. If the character vanished at every
elliptic element with elliptic power, `exists_kp_elliptic_pow_mem` would
force vanishing of every elliptic local value. Local comparison would then
annihilate the trace on every elliptically supported test, contradicting
separation.

`kpEllipticStarNonvanishing` uses the elliptic power fiber calculation of
`KPEllipticPowerFibre`. All roots are translates of $x$ by scalar roots of
unity. The scalar hypothesis gives the same nonzero character value at each
root. The Weyl factor is invariant under scalar multiplication and
`kpStar_scalar_root` makes every lift ratio one. The sum is thus $n$ times
the product of two nonzero factors, the Weyl factor and the character value
at $x$.
