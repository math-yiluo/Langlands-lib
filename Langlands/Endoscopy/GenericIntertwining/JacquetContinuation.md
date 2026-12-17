# Continuing the comparison with a larger Levi

The Jacquet integrals for the two Whittaker functionals in AGIKMS,
arXiv:2410.13504v3, §§1.8, 2.1 and 2.3 can have different convergence
regions. The following argument uses one auxiliary complex line for each
functional. Its parameter zero denotes the point at which that functional
is needed. The lines need not coincide.

For a line of smooth inducing actions $\pi_t$ and a family of inner
functionals $\Omega_t$, `Refinement.OuterConvergence` requires the outer
integrand

$$
 y\longmapsto \Omega_t\big((f_t)_{w_o^{-1}y}\big)\chi(y)^{-1}
$$

to be integrable on the outer Jacquet domain for every section at every
parameter of the continuation region. On flat families the resulting scalar
integral must be analytic there. These hypotheses concern only the inner
functionals and the outer integral.

`OuterConvergence.isOuterJacquet` assumes a continuation of the full
Jacquet functional and the initial integral formula for the inner functional
on the same nonempty open starting region. The latter formula uses the
shifted inducing functional if the long representatives differ by a
parabolic element. For a flat lift of an arbitrary section at zero,
`isOuterJacquet_of_jacquet` identifies the outer integral with the full
functional on that open region. The identity theorem in
`JacquetCell.Continues.eval_zero` gives equality at zero. This proves
`IsOuterJacquet` even when the original inner integral is unavailable at
zero.

`Refinement.coefficient_of_hasWeylIntegral` uses the two outer formulas
at the point of comparison. The Weyl lift lies in a compact subgroup of
the common larger Levi, and the target inducing representation is exactly
the action transported by this lift. The source Levi is closed, the target
radical is a limit of compact subgroups and the inner quotient carries the
pushforward measure. Given both convergent Weyl integral formulas,
`eq_induce_of_hasWeylIntegral` identifies the ambient map $R$ with the
induced inner map $J$. Here $R$ denotes the map given by the **unnormalized**
integral. Applying `localCoefficient_induce` now gives
$C\Lambda'(Rf)=\Lambda(f)$ from $C\Omega'(J\varphi)=\Omega(\varphi)$.
This is a pointwise implication. The analytic hypotheses and existence of
suitable convergence regions are separate inputs.
