# The cameral comparison on relative identity components

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 2.4.8
(p. 37), identifies the open subschemes of fibrewise identity components
under the comparison $J\to J^1$. `CameralNeutralStatement` states this
for the split regular centralizer over the quotient in good characteristic.
It asks for the normalized comparison of Proposition 2.4.2 and a unique
realization of that map by a group scheme homomorphism $f$ to each fixed
model. This $f$ must be an open immersion. For any representatives
$i:C\to J$ and $l:D\to J^1$ of the two relative identity components,
`Cameral.IdentifiesNeutral` requires an isomorphism $d:C\to D$ satisfying
$l\circ d=f\circ i$.

The file proves the following implications used in this formulation.

* For any affine source, `Cameral.realize` transports the natural
  transformation along the inverse of the fixed model's chart and
  applies `AffinePointComparison.map`. The resulting morphism has the
  prescribed values on all affine tests. Injectivity of the chart and
  equality on affine points imply uniqueness.
* Given an open model from Lemma 2.4.6 and a factorization on affine
  tests as in Proposition 2.4.7, `Cameral.Represents.factor` transports
  the isomorphism to group schemes by `AffinePointComparison.iso`.
  Agreement on all affine tests identifies the composite with the given
  realization. This proves the open immersion property.
* `Cameral.identifiesNeutral_of_open` composes a relative identity
  component with an open immersion into a smooth group. Uniqueness of
  the relative identity component of the target then gives $d$ with
  the stated equality.

The application of these implications to the regular centralizer is
stated here without proof.
