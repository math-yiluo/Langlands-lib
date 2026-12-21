# Returning by the inverse representative

`MainDiagram.LiteralInverseStatement` isolates four inputs to the adjunction and
inversion argument for AGIKMS, Theorem 6.5.1, Step 4 (pp. 115–117), using the
left translation normalization of §A.6 (p. 151) and the multipliers of §1.7.
This is a derived statement. For a lift $w$ stabilizing the Levi, `back w` uses
$w^{-1}$ itself. Both ordered products `forthBack` and `backForth` have
central discrepancy one and use `unitLift` for the product lift.

1. The homeomorphism from the same-Levi quotient to the Weyl quotient carries
   `sameMeasure w ρ` to $\rho$. This applies also to `back w`.
2. For a reflection with radical chart, the volume obtained from additive Haar
   measure is Haar and right invariant. Its images under the two quotient maps
   are `maximalMeasure` and `backMeasure`. These measures give `Geometry`
   assuming a compact open Iwasawa subgroup, closed parabolic, reciprocal
   half-moduli and a right invariant Levi measure preserved by the Levi action.
   There is no assertion about a separately chosen opposite measure.
3. For opposite Arthur blocks $B,C$ write $a(s)=B.\mathrm{left}(I,s)$ and
   $b(s)=\zeta C.\mathrm{left}(I',-s)$, using the same self-dual measure.
   Given $b(0)a(0)=1$, both left cocycle laws hold at every $s$ for each
   inducing representation and its translate, with direct scalar one.
4. `leftUnit` records the left scalar at zero as a unit. `reverseCorrection`
   takes the inverse of the product of the two such units, in reverse then
   forward order. With blocks indexed by the two orders of the Levi parabolics
   and inversion fields evaluated at the two representatives, assume opposition
   and $|a(0)|=1$. Then `AdjointScalars` holds on any set for the reciprocal
   forward multiplier and reciprocal corrected return multiplier (evaluated at
   the negative return parameter), with extra forward scalar one.

The opposition and norm conditions remain hypotheses. These claims concern
measures and scalar factors and impose no regularity at singular parameters.
