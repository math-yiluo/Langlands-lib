# The λ-adic trace of the ordinary stalk operator

`ordinaryLocalOperator` is the endomorphism of the ordinary pullback to a
fixed geometric point for two ordinary coefficient maps. With first leg
$f$, untwisted second leg $d$, twisting map $F$, and support point $y$, it
identifies the stalks along $yf$ and $(yd)F$. It then pulls back the twisting
coefficient along $yd$ and the correspondence coefficient along $y$.

`OrdinaryLocalOperatorTraceStatement` gives its categorical trace for the
ordinary coefficient maps supplied by `ComparisonData`. The trace is the
scalar image of the λ-adic trace of `localOperator` for the same point and
coefficient maps.

`ordinaryLocalOperatorTrace` uses `RealizationData.pullbackComp`, naturality
of the realization comparison, and transport along the fixed-point equality
to identify the ordinary stalk operator with the realization of an
endomorphism of the twice-pulled-back lisse system on the point. Applying
sections to this coefficient endomorphism gives `localOperator`. Invariance
of categorical trace under conjugation and `realizedPointCoefficientTrace`
then give the result.
