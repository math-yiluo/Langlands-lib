# Proof of stability of the inner characters

The theorem `Langlands.Stabilization.Local.WeightedCharacters.innerStability`
proves `InnerStabilityStatement` of the module
`Langlands.Stabilization.Local.WeightedCharacters.InnerStability`, following the
reduction in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.3, pp. 1190–1191.

## Three properties of the stable subtraction

`subtract_step` unfolds `StableSystem.subtract` once on ordinary classes: the
value at a node is the input row minus a finite sum, with the constant
coefficients `S.coeff`, of the subtraction at the children applied to the lift
of the fixed transfer. The transfer and the lift do not depend on the input
row, and each child has smaller dimension. Induction on that measure gives
three facts.

* `subtract_linear`: postcomposition by a linear form commutes with the
  subtraction.
* `subtract_meromorphic`: pointwise meromorphic input gives a meromorphic
  result, because each node involves only finite sums with constant
  coefficients and a subtraction.
* `subtract_contour`: integrability with the exponential weight and the value
  of the contour coefficient propagate through the same recursion. The
  auxiliary `weighted_contour` factors the weight through the sum, exchanges
  each constant scalar with the exponential and uses the integral formulas
  for subtraction, finite sums and constant multiples.

## Tempered lines

The results used from earlier modules are `compactComparison` of
`Langlands.Stabilization.Local.WeightedCharacters.CompactComparisonProof` and
`CharacterMaps.compactInvariant_meromorphic`,
`CharacterMaps.compactInvariant_contour` and `meromorphic_eq_of_real` of
`Langlands.Stabilization.Local.WeightedCharacters.CompactSpectralProof`.

`TemperedLine.trace_identity` applies `compactComparison` to the tempered rule
of the line: before stable subtraction, the compact character
`D.compactInvariant (L.K y)` is the trace `L.trace y` composed with the
projected theta row `L.pst ∘ L.θ L.m`. The first fact moves the trace outside
the subtraction, which is the trace identity.

`TemperedLine.meromorphic` combines `CharacterMaps.compactInvariant_meromorphic`
with the second fact.

`TemperedLine.descends`: on a class in the kernel of the stable projection at
`g`, the stable theta input `S.stableTheta L.pst (L.θ L.m) g` vanishes by the
field `stableTheta` of the line, hence by the trace identity the subtracted
character vanishes for every real parameter. Comparing this meromorphic
function with the zero function by `meromorphic_eq_of_real` and using the
continuity at `L.z` given by the field `regular` shows that it vanishes at
`L.z`. The comparison uses no continuation of the inducing trace itself.

## Heights and descent

`TemperedCoefficient.descends`: `CharacterMaps.compactInvariant_contour`
passes the contour coefficient through the Levi
recursion, and the third fact passes it through the stable subtraction. On a
class in the stable kernel every integrand vanishes by
`TemperedLine.descends`, so the coefficient vanishes.

`CompactPiece.vanish`: each piece of the compact descent vanishes on the
stable kernel, since its constant term maps that kernel into the stable kernel
of the lower system (the field `stable`) and its term is a tempered
coefficient there.

In `innerStability`, the given finite expansion of the compact stable
character into pieces gives the first kernel inclusion. In the inner
comparison, every proper term `l < g` vanishes on the stable kernel by the
hypotheses on theta at proper Levis and by the stability of the lower
ordinary characters. The diagonal representative of theta is the inclusion,
so the sole remaining term is the ordinary stable character on the included
class; this gives the second kernel inclusion. The last assertion follows from
the second applied to the class of a test function, using the compatibility of
the inclusion with the classes of tests.
