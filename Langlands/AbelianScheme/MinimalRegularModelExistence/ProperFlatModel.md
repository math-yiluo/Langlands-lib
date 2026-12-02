# Proper flat models over a discrete valuation ring

`Langlands.AlgebraicGeometry.ProperDvrModel.ofProper` constructs a proper flat
model of a proper scheme over the fraction field of a discrete valuation
ring. It returns `ProperDvrModel`, whose pullback square uses the given
fraction field and the supplied generic scheme.

The construction takes the scheme-theoretically dense refinement of
`NagataCompactification` over `Spec R`. The coordinate ring on each affine
open of the model injects into the sections over its inverse image in the
generic scheme. The latter are modules over the fraction field, so the
coordinate rings are torsion-free and therefore flat over `R`. The proof
uses `DvrStableNormalization.flat_of_injective_generic` after comparing
the specified fraction field with `FractionRing R`. The comparison map
from the given scheme to the generic fibre of the compactification is a
base change of the open immersion into the model. It is
scheme-theoretically dominant by flat base change and proper because the
source is proper and the target separated over the fraction field. Its
image is closed and dense, so it is an isomorphism.

The construction uses schematic closure as in *Semistable Reduction*,
Lemma 8.1. Here Nagata compactification provides the proper ambient scheme.

## Sources

- The Stacks Project, *More on Flatness*, Section 38.33, Lemma 38.33.7 and
  Theorem 38.33.8 (tag 0F41),
  `stacks-nagata-compactification-0f3t-2026-12-01`, SHA-256
  `8719daa258c0854e8be2629854f1eae5813e5a8b55f2586e7de7cb743367d07e`.
  [Nagata compactification](https://stacks.math.columbia.edu/tag/0F3T)
- The Stacks Project, version ed88ff78, *Semistable Reduction*,
  Section 8 and Lemma 8.1 (tags 0C2R and 0C2S, p. 33),
  `stacks-project-ed88ff78-semistable-reduction`, SHA-256
  `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
  [Lemma 8.1](https://stacks.math.columbia.edu/tag/0C2S)
