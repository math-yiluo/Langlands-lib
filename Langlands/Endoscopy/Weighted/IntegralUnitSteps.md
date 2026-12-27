# Integrality of the simple transitions at units

Let $R$ be a domain with fraction field $k$. Let a closed split torus of
an integral model have generic map $\varphi$ followed by $f:T\to G$,
where $\varphi$ identifies the generic coordinate torus with $T$.
`integral_cocharacter` shows that $f(c(s))$ is an integral point for any
cocharacter $c$ of $T$ and $s$ coming from $R^\times$.
`integralCocharacter` restricts this composite homomorphism to a map
from $R^\times$ into the integral-point subgroup.

Indeed, transport $c$ back by $\varphi^{-1}$ to obtain $d$. For each
coordinate character $\chi_i$, the value of $\chi_i$ on $d(s)$ is
$s^{\langle\chi_i,d\rangle}$. The same integer power of a unit lifting
$s$ lifts this coordinate. Apply the integral coordinate criterion
`IntegralModel.genericSplitTorusValue_mem_integralPoints_iff` and compose
back with $\varphi$. This proof works for nondiscrete valuations as well.

For a toral Levi model over a local field $F$ we use the valuation ring
of a separable closure $K$. If $s\in K^\times$ has valuation zero, then
both $s$ and $s^{-1}$ lift to the ring and give a unit by injectivity into
$K$. In `LocalLevi.ToralModel.coroot_mem`, the integral splitting of the
torus gives this homomorphism for every coroot. We apply it to the
lifted unit and take the underlying rational section. Cocharacter
evaluation on affine points agrees with the geometric point attached to
the rational section over $K$ by `Facet.CocharacterDescent.value_eq`.

For an integral local Lie family `U`, `LocalLieFamily.unitSteps_le`
proves that `U.unitSteps` is contained in `GeometricLie.modelPoints A.levi`.
The generators are the products of the coroot factors just treated and
the constant simple Weyl representatives. For the latter, the constant
point identifies with the coefficient point of the rational section,
so `LocalLieFamily.weyl_mem` gives integrality. The subgroup property now
gives the inclusion. This supplies the integrality needed in the pinned
diagonalization argument for the unit case of Halleck-Dubé, Lemma 16.17(1),
pp. 155–156.
