# Conjugacy of archimedean norms

`similitudeRealNorm_conj` shows that the real norms computed in two cyclic
charts are conjugate on the lower group. In a cyclic chart, the ordered
product in slot \(i\) is conjugate to the ordered product in slot zero by
the prefix product of length \(i\). Thus the diagonal of the lower norm
and the upper ordered norm are conjugate for each chart. Composing the two
conjugacies gives a conjugacy between the two diagonal images. Evaluation
at slot zero retracts the diagonal map and descends the conjugator.

`SimilitudeArchimedeanMatch.changeChart` applies this result pointwise to the
conjugation-invariant functions in the matching identity. Equality of the
norm integrals yields matching in the second chart. This expresses the
independence of cyclic coordinates in the split archimedean matching used
in Clozel, *The fundamental lemma for stable base change*, Duke Math. J.
**61** (1990), p. 294, condition (e).
