# The Kostant–Hitchin reference object

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.2.4, p. 58,
uses a square root of the twisting line for the Kostant–Hitchin section.
Section 4.3.4, p. 59, records its regularity. In §4.15, p. 84, gluing
uses this section. This module implements the choice of reference in the
geometric product at ground-field parameters.

`HiggsPair.inFiber` pulls a pair back to a test family when its
characteristic pulls back to the specified parameter. The characteristic
identity follows from `HiggsPair.characteristic_pullback`. The open defined
by a field condition pulls back by `HiggsPair.inFiber_fieldOpen`.
For the ground field as a test algebra over itself, the projection from
the family to the curve is an isomorphism. `curveSection` uses its inverse
to read the parameter as a section on the curve. The cancellation identity
`curveSection_spec` recovers the original parameter.

For the twisted pinned group in good characteristic with its Kostant pair
and centralizer comparison, let $L^{\otimes 2}\simeq D$ be the given
square root. `ToralTwist.KostantPair.Centralizer.kostantReference` uses
`regularHiggs` with `twistedRegularOrbit` and `kostantSquareRoot` at the
section on the curve. Its characteristic identity and `curveSection_spec`
give an object of `lineHiggsFiber`. `kostantReference_regular` proves that
its field belongs everywhere to the pulled-back twisted regular open by
pulling back `regularHiggs_fieldOpen`.

For an algebraically closed ground field, impose the remaining hypotheses
of `geometricLoopProduct` on the root datum, finite outer twisting group,
smooth separated curve, marked discs and regular semisimplicity on their
complement. Then `kostantLoopProduct` supplies the product presentation at
the given ground-field parameter with this regular reference. Its comparison
equivalence and orbit bijection concern the groupoid of geometric points.
The construction here makes no assertion about reduced quotient geometry.
