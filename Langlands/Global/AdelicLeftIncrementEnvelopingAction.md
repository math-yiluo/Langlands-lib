# Enveloping differentiation through left archimedean increments

The module `Langlands.Global.AdelicLeftIncrementEnvelopingAction` (namespace
`Langlands.Automorphic.GroupSchemeFunctions`) works over a number field \(F\) with affine
group schemes \(G\) and \(H\) over \(F\), smooth of relative dimensions \(d\) and \(e\), and a
morphism \(j : H \to G\). The groups \(G_\infty = G(F_\infty)\) and \(H_\infty = H(F_\infty)\)
of archimedean points carry the Lie group structures `smoothLieGroup` given by the
smoothness hypotheses, and the commutator calculus hypotheses
`AdelicDifferentialCommutator` for \(G\) and \(H\) make their complexified enveloping
algebras \(U(\mathfrak g)\), \(U(\mathfrak h)\) act by right differentiation
(`plotSmoothEnvelopingAction`, written \(D_G\), \(D_H\)) on the plot-smooth complex
functions on \(G_\infty\), \(H_\infty\) (`InfinitePlotSmoothFunctions`).

For a plot-smooth \(f\) on \(G_\infty\) and \(x \in G_\infty\), the section of \(f\) at
\(x\) is \(m \mapsto f(j(m)x)\) on \(H_\infty\), the pullback along \(j\)
(`plotSmoothPullback`) of the right translate of \(f\) by \(x\)
(`plotSmoothRightTranslation`).

## Statements

`plotSmoothEnvelopingAction_word_eval`. For a word \(w = [X_1,\dots,X_k]\) of real tangent
vectors at the identity of \(G_\infty\), the action of the product
\(X_1\cdots X_k\) (`adelicDirectionalWordEnveloping`) on \(f\) is the iterated
invariant derivative \(X_1(\cdots(X_k f))\) (`groupDirectionalValue`).

`plotSmoothLeftIncrementAction`. For \(a \in U(\mathfrak h)\), the function
\[
  (L_a f)(x) = \bigl(D_H(a)\,[m \mapsto f(j(m)x)]\bigr)(1)
\]
on \(G_\infty\) is plot-smooth, and \(a \mapsto L_a\) is a complex-linear map from
\(U(\mathfrak h)\) to complex-linear operators on plot-smooth functions on \(G_\infty\).
`plotSmoothLeftIncrementAction_apply` records the defining formula.

`plotSmoothLeftIncrementAction_rightTranslation`. \(L_a\) commutes with right translation
by every \(k \in G_\infty\).

`plotSmoothLeftIncrementAction_eq_rightEnveloping`. For \(x \in G_\infty\),
\[
  (L_a f)(x) = \bigl(D_G(\operatorname{Ad}(x^{-1})\, j_*(a))\, f\bigr)(x),
\]
where \(j_* : U(\mathfrak h) \to U(\mathfrak g)\) is the pushforward along \(j\)
(`pointEnvelopingMap`) and \(\operatorname{Ad}(x^{-1})\) is the conjugation automorphism of
\(U(\mathfrak g)\) (`adelicEnvelopingConjugation`).

`plotSmoothLeftIncrementAction_commute`. For \(a \in U(\mathfrak h)\) and
\(b \in U(\mathfrak g)\), the operators \(L_a\) and \(D_G(b)\) commute.

## Proof

The word evaluation is an induction on the word, using that a real generator acts by its
invariant derivative (`plotSmoothEnvelopingAction_real_generator`).

For smoothness, consider \(u(m,x) = f(j(m)x)\) on \(H_\infty \times G_\infty\), smooth
because \(f\) is (`isPlotSmooth_iff_contMDiff`) and the point map of \(j\) is
(`contMDiff_affinePointsTarget`). For a word \(w\) in \(\mathfrak h\), the value
\((L_w f)(x)\) is, by the word evaluation and `foldr_groupDirectionalValue_prod_fst` of
`Langlands.Geometry.Manifold.ProductGroupDirectional`, the iterated first-factor
derivative of \(u\) at \((1,x)\); it is smooth in \(x\) by
`contMDiff_foldr_groupDirectionalValue_prod_fst`. A general \(a\) is a finite complex
combination of words (`exists_adelicDirectionalWordExpansion`), and the corresponding
combination of smooth functions is smooth.

Right translation commutes with \(L_a\) by associativity, \(j(m)(xk) = (j(m)x)k\).

For the right-derivative formula, pullback along \(j\) intertwines \(D_H(a)\) with
\(D_G(j_* a)\) (`plotSmoothPullback_envelopingAction`). Evaluating at \(1\) gives
\((L_a f)(x) = (D_G(j_*a)\, R_x f)(1)\), and the covariance of the action under right
translation (`plotSmoothRightTranslation_envelopingAction`, with
`adelicEnvelopingConjugation_apply_inv`) rewrites this as the stated value at \(x\).

For commutation, both operators are linear in their enveloping arguments, and the
words span the enveloping algebras (`span_adelicDirectionalWordEnveloping`), so it
suffices to treat words \(u\) in \(\mathfrak h\) and \(v\) in \(\mathfrak g\). The right
derivative of \(f\) along \(v\) evaluated at \(j(m)y\) is the iterated second-factor
derivative of \(u(m,y) = f(j(m)y)\), because left translation commutes with the
enveloping action (`plotSmoothEnvelopingAction_leftTranslation`) and by
`foldr_groupDirectionalValue_prod_snd`. Thus both \(L_u D_G(v) f\) and \(D_G(v) L_u f\)
evaluate at \(x\) to iterated derivatives of \(u\) at \((1,x)\), along \(u\) in the first
factor and \(v\) in the second factor, in the two orders. These agree by
`foldr_groupDirectionalValue_prod_commute`.

## Provenance

The operator \(L_a\) is the derivative of a function along left increments
\(m \mapsto f(mx)\) through a subgroup, as used for the action of the centre of the Levi
enveloping algebra on automorphic forms on \(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\).
The identity \(L_a = D_G(\operatorname{Ad}(x^{-1}) j_* a)\) at \(x\) is the standard
conversion between left and right invariant derivatives on a Lie group.
