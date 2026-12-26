# Proof of the single proper trace for the two twists of rational $GL_2$

The theorem `glTwoSeparation` proves `GLTwoSeparationStatement`.

## Common data

`glTwoFamily` (at universe `0`) supplies the measured Borels `b`, the
normalizer dichotomy for the rational diagonal image
`parabolicLeviRationalImage ℚ b.X.p b.X.l`, and, for every datum with trivial
`ω` whose twist is the identity or `GLTwoTransfer.pinned`, a `ProperFamily`
with Levi index `Unit` whose Levi has this image. The `ProperInputs` are
assembled from `leviHeightAction`, `inducedRealization`, `inducedTransfer`
and `standardTerms`.

The family result is applied to the pinned datum `Pinned.datum ℚ 2` and,
for every real height coordinate `e`, to `ordinaryDatum b.D.hG e`. In both
data the characters `ω` and `ξ` are trivial by definition. By
`Datum.splitTest_zero` the test on the height-zero slice is
$(\det)^{-1}f$, where $\det$ is the `centralDeterminant` of the twist.
For the pinned datum `Pinned.determinant` gives $\det=2$, so the scalar is
$c=1/2$. For the ordinary datum `ordinaryDatum.splitTest_zero` gives the
test itself, so $c=1$.

## The reduction `TwoTraces.reduce`

This private lemma proves `GLTwoSelected` for a datum with $\xi=1$, twist
the identity or the pinned involution, slice normalization
$B.\mathrm{splitTest}(f)(g,0)=c\,f(g)$, and a family whose Levi has the
diagonal image and satisfies the normalizer dichotomy.

`glTwoCoefficient`, applied with the height action of the `ProperInputs`
to the parabolic of the family, puts the exchange element in the twisted
normalizer, gives the determinant $-2$ on its class, identifies every
regular class with that class and computes the coefficient $1/4$. Since
$-2\neq 0$ the exchange class is a `RegularClass` $q$. Subtype
extensionality identifies every regular class with $q$. As the Levi index
is `Unit`, the pair $i=((),q)$ is the only element of `R.Pair`, and the
singleton $\{q\}$ gives the finite type on regular classes.

For the spectral part, $\xi=1$ and `characterTwist ρ 1 = ρ` turn the two
`CountedDiscreteSpectrum` hypotheses, for the canonical right action and
for each induced source, into those that `countedSeparation` requires for
`B.action` and for the $\xi$-twisted induced representations.
`countedSeparation` then gives `Realizes` and `Standard` for the ambient
operators, integrability of the tests for Haar measure and of the sliced
tests for the slice measure, and the absolutely summable radius sums. For
each image label it gives: the translated label equals the original one
when $\xi=1$; the fibre operators are trace class; the integral of
`mwSum` is the weighted sum of their traces over `R.Pair`; and
`DiscreteTermSeparation` holds with this sum.

The slice normalization identifies the sliced test with $k=c\,f$.
`Finset.sum_eq_single` reduces the weighted sum to the term at $i$, whose
coefficient is $1/4$. Finally `SelectedFourier.shift_one` removes the
trivial character shift from the integrated operator, so both the
integrated proper sum and `DiscreteTermSeparation` contain the single trace
$\tfrac14\operatorname{tr}(X_{j,i}(k))$.
