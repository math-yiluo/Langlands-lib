# A Levi interval of unit values from two quotient charts

`LeviRootRow.MovingValues` gives a criterion for realizing the family in
the deformation formula of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–196. Its two quotient
conditions come from `MovingUnitTermStatement`, which separates the
analysis of generic shifts and the centralizer calculation as in Arthur,
*The local behaviour of weighted orbital integrals*, §5 (5.5)–(5.7),
pp. 248–249, and §6 (6.1)–(6.2), pp. 250–251.

## Analytic hypotheses

Fix a `UnitDeformation` with moving point $P.p(h)$ and orbital measure
on $Z\backslash G$. `UnitDeformation.HasCharts` uses this measure in
two applications of `OuterMeasures`. Both require compatibility of Haar
measures on the intermediate subgroup and on $Z$.

* In the first chart the generic point is a central translate of one
  point in a twisted Levi. A continuous invariant map controls the fibers
  in which the radical stabilizers have isolated identity. The hypotheses
  include a contracting radical, the Levi–radical–level decomposition,
  integrability against Schwartz–Bruhat functions in the Levi and a
  translation rule for the heights.
* In the second chart the unit test has a uniform compact support bound
  in the outer quotient for generic shifts near one. Over this bound
  each inner fiber of the modified integrand agrees eventually with a
  finite linear combination of `parabolicTerms`. The combination and
  neighborhood may depend on the representative.

`HasCharts.pair` applies `movingUnitTerm` to deduce generic integrability
of each intermediate integral and the `MovingOrbit.Outer` bound. Together
with the identified coefficient, the generic value and the unshifted
normalization these give membership in `unitIntegralPairs`.

## The root coordinates

`MovingValues` specifies one such deformation for $[L,H]$, with a
`LeviEmbedding` in the given root row and a `RootMap` to the prescribed
list. The input function $J_R$ must agree generically with the twisted
unit integral on the flat of $R$. The specified unshifted scalar must be
`limUnder` in general position of the single modified integral on the
same quotient. This is a normalization hypothesis. It does not require
an expansion of $J_R$ or the limit of a sum over the interval.

`MovingValues.pair` uses `RootMap.coefficient_eq` for the signed moments
on the relative normal spaces and `HasCharts.pair` for the integrals.
The equivalence in the conclusion can use any labeling of the interval
provided the moments and the ordinary values use the same labels. This
criterion does not assert existence of the charts or the ordinary value
identifications.
