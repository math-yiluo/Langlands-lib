# Character images of condensed coefficient pushforwards

Throughout, \(\Lambda\) is a commutative condensed ring, \(Y\) is a
scheme over a scheme \(X\), \(G\) is a finite commutative additive group
of order \(n\), \(\sigma_a\colon Y\to Y\) are maps over \(X\) indexed by
\(a\in G\), and \(\chi\) is an additive character of \(G\) with values in
the global sections of \(\Lambda\). The coefficient pushforward is the
direct image to \(X\) of the regular \(\Lambda\)-module on \(Y\).

The averaging endomorphism `condensedProjector` of the coefficient
pushforward is the sum of the deck pullbacks with the coefficients
\(\operatorname{inv}(n)\chi(-a)\). Here \(\operatorname{inv}(n)\) is
`Ring.inverse n`: the inverse of \(n\) when \(n\) is a unit in the
global sections of \(\Lambda\), and zero otherwise. The constant
coefficient maps act by scalar multiplication on the regular module,
and pushforward is linear for these scalars. This identifies the
endomorphism with `ArtinSchreierUnit.actionProjector`. When
\(\sigma_{a+b}=\sigma_a\circ\sigma_b\), the inclusion of its image
satisfies the eigenrelation
`condensedProjector_image_eigen`: composing it with the pullback along
\(\sigma_b\) multiplies it by \(\chi(b)\). The proof cancels the
epimorphism onto the image. It needs no hypothesis on \(n\).

Let \(i\) be a map from a coefficient module \(F\) on \(X\) to the
coefficient pushforward. Its adjoint is the map from the pullback of
\(F\) to \(Y\) to the regular module on \(Y\). Evaluation of \(i\) along
a map \(s\colon T\to Y\) over \(X\) is the corresponding sheet
projection composed with pullback of \(i\). The composition comparison
for pullbacks identifies this with the pullback along \(s\) of the
adjoint, followed by the regular-unit comparison. Hence, if the adjoint
of \(i\) is an isomorphism, evaluation at every \(s\) is an isomorphism
(`isIso_condensedEvaluation_of_adjoint`), and
`condensedRootEvaluationIso` is the resulting trivialization of the
pullback of \(F\) to \(T\). Translation of \(s\) by \(\sigma_b\)
multiplies the evaluation of the image inclusion by \(\chi(b)\),
because coefficient pullback and evaluation are linear
(`condensedProjector_evaluation_eigen`).

The recognition theorem `isIso_condensedEigenmap_factor` has the
following hypotheses. The map \(Y\to X\) is finite étale and
surjective. The group \(G\) acts on \(Y\) by automorphisms over \(X\),
and any two points of \(Y\) with values in an algebraically closed
field and the same image in \(X\) differ by this action. The order
\(n\) is a unit in the global sections of \(\Lambda\). The map \(i\) is
an eigenmap for \(\chi\) in the sense of `CondensedEigenmap`: it
satisfies the eigenrelation for every deck map and its adjoint is an
isomorphism. Under these hypotheses the composite of \(i\) with the
map onto the image of the projector for \(\chi\) is an isomorphism.
The imported theorem `condensed_isotypic_recognition`, which has the
same hypotheses, gives a pro-étale cover of \(X\) on which this holds,
and joint conservativity of the pullbacks gives it over \(X\).
