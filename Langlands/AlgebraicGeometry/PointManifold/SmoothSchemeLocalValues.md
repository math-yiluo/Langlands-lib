# Analytic stalk evaluations of local sections on smooth scheme points

Let `K` be a complete nontrivially normed field and `X` a scheme over
`Spec K`. For an identity-test point `p`, an open `U` containing the image of
the closed point and a section `a` over `U`, `Picard.pointEval X p` evaluates
the germ of `a` at that image in `K`.

The lemma `pointEval_germ_eq_appLE` computes this value by pulling `a` back
along `p` to `Spec K` and applying `Γ(Spec K, ⊤) ≅ K`, using Mathlib's
`Scheme.germ_stalkClosedPointTo`. By `mem_of_openOverι`, points factoring
through an open subscheme have closed-point image in its defining open.
If `p` factors through an affine open subscheme over `V ⊆ U` via `r`, then
`pointEval_germ_openOver` computes the value by regular evaluation at `r` of
the restriction of `a` to `V`. This compares the two pullbacks with
`regularEvaluation_eq_pullback` and `Scheme.Hom.appLE_comp_appLE`.

Assume now that `X` is smooth of relative dimension `n` and give the points the
atlas `smoothSchemePointCharts`.

The lemma `eventually_mem_open` uses a local inverse of the inclusion of
an open subscheme to show that the points whose image lies in a given open
form a neighbourhood of each of them. If two sections have the same germ at
the image of `p₀`, then their restrictions agree on a smaller open by
`TopCat.Presheaf.germ_eq`. The lemma `eventually_eq_of_germ_eq` deduces that
functions agreeing with the respective stalk evaluations agree near `p₀`.

The theorem `contMDiffAt_of_pointEval` proves that a function agreeing with
the stalk evaluations of `a` on `U` is analytic at each point of `U`. Near
the point it equals the regular evaluation of the restriction of `a` to an
affine open, composed with `smoothAffineRationalPointDiffeomorph` and the
analytic local inverse of the affine open inclusion. The Library's
`smoothAffine_contMDiff_regularEvaluation` gives analyticity of the regular
evaluation.
