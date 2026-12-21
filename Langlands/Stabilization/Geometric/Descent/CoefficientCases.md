# The §7 coefficient cases in the descent induction

Arthur, *A stable trace formula II. Global descent formulas*, p. 15,
assumes Global Theorem 1 of *A stable trace formula I*, §7, pp. 92–95,
for groups of smaller derived dimension and, for a group that is not
quasi-split, its quasi-split inner form. `CoefficientCases` relates this
hypothesis to the auxiliary inputs in the coefficient recursion of §7.

`EllipticCase.toCoefficientCase` forgets the presentation of the quotient.
The central torus is the kernel of the given projection. The character,
place set, tests, bases and coefficient family are unchanged, so there is
no choice of new measures or comparison of different bases. `coefficientCases`
is the image of a set of descent problems under this map.

`inductionHypothesis_iff` rewrites the induction hypothesis by taking
preimages of cases in this image. `inductionHypothesis_iff_smaller`
restricts the quantifier to `smallerCases` because `InductionStep` implies
`Smaller`. The converse implication between these two relations is not
needed. In particular the inner form condition at equal dimension remains
explicit.

`InductionHypothesis.auxiliary` takes a case in an image closed under the
proper auxiliary extensions, a proper input and a proof of the induction
step on its auxiliary group. Closure supplies a compatible family with
`Uses`, which identifies the elliptic indices and the two lower coefficient
functions, including the admissibility cutoff in the elliptic function.
The `smaller` field puts the family in `smallerCases`. Applying the
restricted hypothesis then gives both assertions of Global Theorem 1 for
that same family. Closure and the induction step are hypotheses here.
