# Compact restriction in the untwisting chart

`ChartRestrictionStatement` connects the rational point construction in
Mœglin–Waldspurger, volume I, III.2.3 (1)–(3), p. 326, to the compact
restriction and normalization of III.2.4, pp. 326–327. It supplies the
`CompactInclusion` used in `CentralizerRestriction` and a criterion for
the `NeutralFactor` used in `ParabolicRestriction`.

The two `SourceSpace` objects are over a non-archimedean local field.
The additional group $D$ is locally compact, second countable,
Hausdorff and abelian, with its Borel measurable space and a chosen Haar
measure. The target Haar measure is right invariant as well as left
invariant. `RestrictionChart` specifies the following inputs.

* The rational groups already form a `TwistExtension` satisfying
  `Untwists`. In particular the source chart embeds by $j(p)=i(p)t$.
  The target twist acts as the identity on rational points. Regularity
  of the image is supplied in the algebraic sense of `RegularModel`.
* For each regular point, `FixedExtension` requires an injective linear
  map intertwining the two adjoint differentials. Every vector on the
  target side is the sum of an image vector and a fixed vector. This
  records the contribution of the extra central directions. The
  discriminant comparison is a conclusion of the construction.
* The source character is the restriction of the target character. At
  each image point the latter is trivial on its full centralizer.
* The ambient and full centralizer measures satisfy the two volume
  identities of `WeilRestriction` for the same Haar measure on $D$.
  `StabilizerVolume` writes the inverse image of a compact open
  subgroup using its underlying subset of the ambient group.

The resulting inclusion uses the original $i$ and $j$. If at a given
regular point the rational points of each neutral centralizer exhaust
the corresponding full rational centralizer, the same inclusion also
admits a `NeutralFactor` there. This extra hypothesis concerns rational
points only. The statement does not assert connectedness of algebraic
centralizers, construct the reductive groups, or establish the geometric
inputs on regularity and Lie algebras.
