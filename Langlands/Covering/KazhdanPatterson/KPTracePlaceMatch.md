# Local orbital matching in the coordinates of the adelic cover

`kpTracePlaceMatch` is the weighted local equality on the centralizer quotient of the local image of a rational matrix. It uses the two Weyl factors of `KPTraceWeightedOrbit` and quantifies over regular right invariant measures. The covering element is an explicit argument.

At a finite place `kpTraceFiniteMatch` asks for `KPHeckeIntegralIdentity` at every local matrix with regular semisimple power, using the twisted star map. The covering test is expressed on the local factor of the adelic cover and transported to twisted coordinates for this identity.

`kpTrace_coverOrbitalIntegral_equiv` proves invariance under a change of covering coordinates preserving the base. The images of the section values are lifts of the same representatives, so `sectionMap_inv_mul_mul_eq_of_projection` identifies the conjugates pointwise. `kpTraceFiniteMatch.to_place` applies this result to `kpTraceTwistedEquiv` when the given covering element maps to the twisted star image. Regular semisimplicity persists under scalar extension and base change preserves powers, giving the required Weyl factors.

`kpTraceFiniteMatch.of_centralAverage` derives finite matching by evaluating `AreKPCentralAverageMatching` at a character with the specified coefficient and scalar power values. Composing the pullback with the inverse coordinate equivalence recovers the original covering average.
