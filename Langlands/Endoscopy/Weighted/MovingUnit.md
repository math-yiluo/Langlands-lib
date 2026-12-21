# Two quotient bounds for moving twisted units

`MovingUnitStatement` gives a criterion for the families `unitTerms` in
the deformation of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195. It separates convergence
of intermediate integrals from descent to a centralizer as in Arthur,
*The local behaviour of weighted orbital integrals*, §5 (5.5)–(5.7),
pp. 248–249 and §6 (6.1)–(6.2), pp. 250–251. The assertions are derived
criteria. This module gives no proof.

## Projected weights

For a root set $\Phi$ and a Levi space $a$, let $L$ be one of the
intermediate Levi spaces. Consider two full height families on $a$ and
projections on $L$ in the sense of `HeightsUnder`. Assume all four
negatives are positive orthogonal. `ProjectedInvarianceStatement` says
that if the full heights differ by a common translation on the chambers,
the two projected twisted weights coincide. The projected convex hulls
then differ by a translation, which preserves their volume.

## Two integrations in stages

Take `UnitDeformation` with stabilizing subgroup $Z$ and a single
ambient quotient measure on $Z\backslash G$. Use two systems of
`OuterMeasures` over this measure. The intermediate subgroups $L,H$
are identified with $M,C$ respectively. Each contains $Z$. Their inner
quotients use the original measure on $Z$ under the given identifications.
In this part $L$ denotes a subgroup of $G$.

* For $L$, suppose the moving points are generically central translates of
  a fixed point in a topological twisted Levi space, with equivariant
  inclusion on both sides and continuous invariant class map. Use a
  contracting chart, $G=LNK$ for the unit level $K$, and isolation on
  the radical over each generic shifted class. Require absolute convergence
  of the unshifted Levi integral on every Schwartz–Bruhat test. Require
  the full heights to change under $j(l)gk$ by a chamber-independent
  translation $d(l)$ with $d(1)=0$. `UnitIncidenceStatement` gives a
  compact bound in $L\backslash G$ that may depend on the shift.
  Projected invariance allows `ShiftedUnitIntegrabilityStatement` to apply.
* For $H$, intended as the semisimple centralizer, require one compact
  bound in $H\backslash G$ on the support of the conjugated test for all
  sufficiently small generic shifts. Over each representative in this
  bound assume an eventual expansion of the inner integrand in the span
  of `parabolicTerms`, as in `IwasawaFiberStatement`. The threshold may
  depend on the representative. The unit test, unramified character and
  height law give right level invariance of the modified integrand,
  using the weight formula only where the test is nonzero. Its descent
  to the quotient is locally constant.

`MovingUnitTermStatement` concludes eventual `IntegrableAt` for the
intermediate weights and `MovingOrbit.Outer` for the modified integrand.
It puts the family in `unitTerms` for any enumeration matching the signed
coefficients and the intermediate values in general position. The uniform
bound and inner expansions in the second step remain hypotheses.
