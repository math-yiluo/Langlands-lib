# A regular centralizer for each pinned form

`PinnedCentralizerStatement` combines the pinned realization of the
Kostant section with the regular centralizer in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §1.3.3 and §§2.1–2.2. It makes the order of the
choices explicit and records the compatibility of the resulting data.

Fix a field and a based root datum `D` satisfying `GoodCharacteristic`.
One can choose the characteristic map, the Kostant section and the
extension $q$ of the regular comparison on the split group before
choosing a scheme over the field or an étale torsor for the based
automorphism group. For every such scheme and torsor the toral twist and
the pinned group form exist. Each pair of realizations admits
`PinnedKostant` data, including the twisted maps and the Weyl cover.

For every such `K`, `ToralTwist.KostantPair.Centralizer` on `K.pair`
packages the following conclusions for the same $q$.

* The stabilizer $J$ on the twisted section is affine, smooth and
  commutative over the invariant base. `Centralizer.J` bundles this
  group as a commutative group scheme.
* The morphism $\chi^*J\to I$ agrees with $q$ in every outer frame.
  It uniquely extends the regular transport formula, is equivariant and
  is an isomorphism over the regular open.
* The characteristic map on that open is smooth. The section gives
  a neutralization over each parameter with `SectionGerbeCoherence`
  under pullback. On the full quotient, the comparison supplies the
  twist by a $J$-torsor with the same parameter and image in the Lie
  scheme, in the sense of `ActsOnQuotient`.
* The data include the dilations of the toral twist and Lie scheme,
  the principal cocharacter and the compatible dilation of $J$. For a
  scalar $t$, dilation by $t^2$ on $J$ conjugates the ambient group
  element by the principal cocharacter at $t$.

The simultaneous choice and the square formula are derived consequences
of the comparison and the equivariance of the Kostant section. This
module defines the data and states the existence assertion.
