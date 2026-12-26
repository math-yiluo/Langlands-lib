# The classical normalizing factor on the original group

These nonarchimedean reductions for AGIKMS v3, Theorem 1.8.1(1),
use the change of representative in Lemma 2.1.8 and the inversion
calculation of §§2.1–2.3. The ambient group may be disconnected.

`PairAssembly.WeylWeights.ambientOperator` uses the canonical
`SameLeviFamily.normalizedValue` at zero on the parabolics with the
original Levi. Its scalar normalizer is `W.normalizer`, given by
`ArthurNormalization.normalizingFactor` for the classical frame and
dual weights. It uses the left translation of the original Weyl lift
and the scalar `W.base` given by `PadicClassical.arrow`. Both comparison
theorems require existence of a normalized value, so the default for
failure of existence is never used.

`ambient_cancellation` identifies the product of the inversion table
normalizer with the inverse of the corrected scaling factor on a punctured
neighborhood of zero. It uses the weight and field decomposition of the
frame for the ordered list and the nonvanishing in the scalar reduction.
Given transport of the table by a signed permutation and a list enumerating
its inversions without repetition, the limit of the coefficient product
times the table normalizer is one. The correction is analytic at zero
and has value `W.base` there.

* `ordinary` applies this computation to a Jacquet line on the ambient
  lift with compact representative. It assumes the ordered meromorphic
  entry and the coefficient identity for its unscaled Weyl operator
  on a set accumulating at a point of the Jacquet domain. The resulting
  `WhittakerEquation` compares the target functional after the ambient
  operator with the source functional.
* `projected` uses the same computation for the original self-lift
  \(u_0\). The Jacquet line is now for \(u_0\varepsilon^{-1}\) on the
  model translated by \(\varepsilon\). Only this residual representative
  must lie in the open subgroup. On an accumulating set in the continuation
  domain the original ordered entry must realize the same-Levi integral
  and every projected constituent must realize its Weyl integral with
  the table coefficient product. `ProjectedLine.exceptional_of_integrals`
  transfers this to the `ExceptionalEquation` with left translation on
  the source and alignment on the target. It uses the three quotient
  measure comparisons, compact membership of the original lift and the
  translation, Iwasawa decomposition for the original source, flat
  extensions on the two residual models and closedness of the translated
  source Levi.

Both results are implications with explicit frame and spectral data.
They do not construct the frame, projection data, analytic families or
the constituent coefficient comparisons for every group and inducing
representation in the theorem.
