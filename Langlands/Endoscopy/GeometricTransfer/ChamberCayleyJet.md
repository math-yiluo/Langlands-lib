# Continuous one-sided derivatives of invariant integrals

Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123 study Taylor
expansions on chambers at a semisimple point. Here we treat continuity in
the test for the ordinary connected group invariant integral, with the
rho-cover conventions of `InvariantIntegralRegularityStatement` and the
Harish-Chandra Schwartz topology of `Schwartz`.

For a `Source` $T$, a ray in an imaginary sector and a list of derivative
directions, `IsJet` asks for an imaginary-regular smooth continuation
agreeing with the invariant integral on regular points, whose indicated
derivative has the prescribed limit along the positive ray.
`Extension.isJet` supplies such a limit from the Taylor differential at
zero of any smooth sector extension. The approach direction can differ
from all the derivative directions.

`IsJet.add_smul` uses integrability on regular orbits, linearity of the
quotient integral, and the rho-cover derivative formula `Jump.wordAdd`.
`jet_bound` applies the weight-zero estimate of `invariantIntegralRegularity`
at points of the ray sufficiently close to zero, then takes the limit.
Replacing each real weight $s$ of a test seminorm by $\max(s,0)$ gives a
finite bound in the defining Schwartz seminorms. The constants and
seminorms work for every sector of $T$ for a fixed derivative word.
Applying the bound to a difference for the zero test proves uniqueness.

`extend` chooses a smooth extension for each test. `jet` evaluates its
Taylor differential on a given tuple of directions as a continuous complex
linear functional. Uniqueness gives linearity and `jet_eq`, and the finite
bound gives continuity at zero. `continuous_homogeneous` specializes to the
diagonal with the inverse factorial used in `RayJet.homogeneous`. These
results do not require a continuous choice of extension away from zero.
