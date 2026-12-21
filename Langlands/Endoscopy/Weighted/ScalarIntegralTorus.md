# Integral Levi tori and scalar extension of parabolic charts

Let $C$ be local Levi data over a nonarchimedean local field $F$. The integral
torus and the charts of the local model have the following properties, derived
from the pinned torus and model conditions in `LocalLieFamily`.

* `LocalLevi.maximal` proves that the torus of the Levi, mapped into the ambient
  group, is maximal. Its inclusion becomes the ambient pinning inclusion up to
  a source isomorphism over the separable closure. Closedness and maximality
  descend along that extension.
* `LocalLevi.integralLeviTorus` uses the torus in `LocalLevi.Integral` to
  construct an `IntegralLeviTorus`. The relative torus is affine and smooth,
  so together with its given generic fibre isomorphism it defines an integral
  model. The compatibility square supplies the morphism of models.
* Conversely, in a reductive ambient model `IntegralLeviTorus.special` recovers
  the torus clause of integrality. The model of the torus is commutative by
  generic commutativity. Its morphism is closed and fibrewise maximal by
  `IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus`. Evaluating at
  the residue field gives the required maximality on the special fibre.

Suppose $K/F$ is an extension of nonarchimedean local fields with compatible
maps of the valuation rings and fraction fields. `IntegralLeviTorus.baseChange`
pulls back the morphism to the upper valuation ring. Naturality of the generic
fibre comparison gives the new compatibility square, and
`maximalTorusBaseChange` preserves maximality over $K$ for a smooth affine
ambient group. The ambient model is reductive by the two fibre criteria over
$F$ and base change (`LocalLevi.reductive_baseChange`).

For an algebraic extension and integral $C$, `LocalLevi.charts_baseChange`
constructs a complete collection of upper parabolic charts. The first lower
chart supplies one rational parabolic with the required Levi after extension
by `ScalarParabolics.ascent`. The extended integral torus supplies the
coverings for *all* upper parabolics by `IntegralLeviTorus.charts`. The proof
requires no assertion that every upper parabolic descends.
