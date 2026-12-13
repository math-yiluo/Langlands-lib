# Central characters on Zuckerman cohomology

The module `Zuckerman.lowestVermaModule` applies `Zuckerman.pairModule` from `ZuckermanCohomology` to the action in `CompactCartanLowestVerma`. It takes the relative subalgebra and the cohomological degree as arguments. For groups of inner type, `lowestVermaModule_central` gives the scalar action of the center at the original compact Cartan parameter in all degrees. This assertion also applies to degrees in which the cohomology vanishes.

## Enveloping action on cohomology

Suppose a Lie algebra acts on coefficients by operators commuting with the action defining relative cohomology. For an enveloping algebra element $a$ and a relative cocycle $z$, `inducedLie_lift_mkQ` constructs a relative cocycle representing $a[z]$ whose values are obtained by applying $a$ to the values of $z$. The proof lifts $a$ to the tensor algebra and uses induction. Generators act by the cocycle maps from `ZuckermanCohomology`, and for products the right factor gives a representative to which one applies the left factor. If $a$ acts by a scalar on coefficients, equality of cocycles follows by pointwise comparison with the scalar multiple of $z$. This proves `inducedLie_lift_scalar`.

## The adjoint twist

On representative functions, `twisted_lift_apply` extends the pointwise Lie action to the enveloping algebra by tensor algebra induction. Evaluation at $k$ changes the acting element $a$ to $\operatorname{Ad}(k)a$. For a central element, `innerTypeEnvelopingCenter` identifies this with $a$. Thus the same scalar acts on representative functions as on the original coefficients. Applying the cohomology result to the diagonal compact Lie action gives `lieAction_central`. The specialization uses `compactCartanLowestVermaAction_central`.
