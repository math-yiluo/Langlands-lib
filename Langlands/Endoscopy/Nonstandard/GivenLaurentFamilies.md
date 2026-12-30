# Pinned realization of a given unramified family

The integral identity in `Nonstandard.NgoFullLeviStatement` of
`UnitTransferReduction` concerns two supplied stable Lie families.
These three internal statements isolate what is needed for each family
separately. They draw on the pinned realization in `LaurentModel`, the
comparison of ordinary sums in `LocalOrbitSection`, and the one-sided
comparison in `NgoRealizationSteps`. This module states the comparisons.

## The integral frame

`GivenLaurentFrameStatement` works over a nonarchimedean local field
$F$ of prime characteristic $p$ with a field $k$ mapping into its valuation
ring. Let the finite group action on the based datum preserve the simple
roots. Fix the full Levi, an unramified quotient, a real frame and an
unramified stable Lie family $U$. Suppose $p$ does not divide the order of
the Weyl group. Choose an étale right torsor over the integers and a frame
on its geometric generic fibre transforming by the quotient.

The ambient integral model in the full row of $U$ admits a `PinnedFrame`
for this torsor. It comes with an isomorphism from a twist of a split
pinned group over $k$, and the torus identification over the separable
closure respects the inclusion and the characters pulled back through the
row's parameter restriction. The point of using the full row of $U$ here
is that its integral model is already fixed. `LaurentModelStatement` gives
a model with the same diagram. A comparison at the zero cocharacter in
`LocalFaceModelStatement` is the natural way to transport its frame.

## The ordinary integral

`AmbientUnitSectionStatement` allows an arbitrary Levi subset and an
ordinary local Lie family over a nonarchimedean local field. Fix Lie
schemes for the integral and generic ambient groups, a regular parameter,
an ordinary chart and an isomorphism from the chart torus to a torus $J$.
Suppose the family uses the given Haar measure on the chart torus via
some identifications with the class stabilizers at this parameter.

Then $J$ identifies with the stabilizer of the Lie section of the
ambient base vector, and the section has finitely many rational classes
over the separable closure. With these witnesses the ordinary unit sum
equals the orbital integral of `LieSection.ofTangent` for the pushforward
Haar measure on $J$. The comparison uses the ambient representatives
of `LocalAmbientOrbits` to pass from the Levi classes to the classes in
`LieSectionIntegralStatement`. This explains why the Levi embedding can
be retained in this version of the unit sum comparison.

## One side over the Laurent field

`GivenLaurentHalfStatement` specializes to $F=k((t))$ for finite $k$
of good characteristic for the based datum, with the same action on
simple roots and the full Levi. Fix the quotient, real frame, characteristic
prime $p$, an unramified family $U$, torsor and geometric frame as above,
and assume `GroupGoodAt` at $p$. Fix a toral twist and its Weyl data.
For every integral regular parameter, chart over a toral point $X$ and
Haar measure used by $U$ in this chart, the statement gives

* an integral characteristic section with regular generic parameter $c$
  whose geometric pullback is the image of $X$ in the chosen frame,
* a cameral torus at $c$, a pinned orbit, and an isomorphism from the
  chart torus to the cameral torus identifying the two character charts,
* the pushforward Haar measure and the equality of the stable value with
  `toralDiscriminantFactor X` times the pinned orbital integral for this
  measure.

The first two comparisons supply the model and the integral for this
version of `LaurentHalfStatement`. The stable value uses the supplied
family's own measures. No condition on the order of the torsor group
relative to $p$ occurs here.
