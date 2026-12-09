# The Lie algebra comparison for the Harris real similitude group

`harrisSimilitudeLieBridge` proves `HarrisSimilitudeLieBridge`. The complexified
graph equivalence carries the tensors `1 ⊗ X` to `1 ⊗ e(X)`, where `e` is the
real graph equivalence. This identifies the real forms. The adjoint action
in either pair is the complexification of conjugation by the underlying
similitude point.

The real graph coordinate records the infinitesimal multiplier. Skewness
under the positive adjoint forces that coordinate to vanish. With zero
infinitesimal multiplier, skewness is equivalent to commuting with the
Kottwitz homomorphism, since commuting with its value at `i` suffices.
The map `unitaryLieProjection` subtracts the scalar section of the
infinitesimal multiplier and takes values in its kernel. The equivalence
`commute_unitaryLieProjection_iff` keeps the projected vector in the
centralizer, so the real graph equivalence sends it into the compact Lie
algebra of the Cartan realization. By `coe_unitaryLieProjection` and
linearity of `lieScalarSection`, the difference from the original vector
is half its infinitesimal multiplier times `lieScalarSection 2`.

The complexification of the real centralizer maps onto its complex Lie span
under the inclusion. Extending the real decomposition to tensors gives
the sum of a compact vector and one complex multiple of the scalar
generator. The formula `coe_lieScalarSection` gives the generator algebra
coordinate `1`, so the generator exponentiates into the positive split component.
Conversely, an exponential curve in that component commutes with the
Kottwitz homomorphism, and differentiation shows the same commutation for
its real initial velocity. The compact Lie algebra contributes the complex
span of its real compact vectors, which already commute with the
homomorphism.

For tangent curves, the graph derivative theorem recovers the ambient
derivative from tests against real linear functionals on the algebra
coordinate. In the reverse direction, composing the ambient derivative
with the first projection and any such functional recovers the tests in
the Harris pair.
