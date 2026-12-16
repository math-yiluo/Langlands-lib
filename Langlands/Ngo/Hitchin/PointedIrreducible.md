# Smoothness and geometric irreducibility of the pointed base

`Langlands.Ngo.Hitchin.PointedIrreducibleStatement` formulates Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §5.3.1 and Lemma 5.3.2
(published edition, pp. 93–94). It concerns the scheme of lifts at a
fixed rational point of a smooth proper geometrically connected curve.
The twisting line bundle satisfies
\(\deg D > 2g(X)\).

The scheme \(A\) represents the functor of sections of \(C\) on the
curve. The chosen representation gives the universal characteristic
`evaluation X e`. Over the open where it is regular semisimple at the
mark, `pointedBase` parametrizes its lifts to \(T\) at that mark. The
map in the conclusion forgets the lift, includes this open in \(A\),
and projects to the field. The assertion is that this map is smooth
and geometrically irreducible.

The formulation allows any field and any surjective toral map
\(\pi:T\to C\) between bundles with `HasSplitPresentation` for \(D\).
For the toral bundle the weights are one. For the characteristic
bundle they are the positive degrees of the invariant coordinates.
The regular semisimple open in the characteristic bundle is required
to meet each fibre, a geometric condition which does not require a
rational regular element over the ground field.

The reduction in the proof of Lemma 5.3.2 uses evaluation at the mark
as in §4.7.2. `evaluateAtMark_left` identifies the evaluation map of
the pointed square with `pointEvaluation` by definition. The degree
bound is used to obtain smooth evaluation with geometrically
irreducible fibres. The toral fibre is a vector space, and its regular
open is nonempty by the two surjectivity hypotheses, which persist
under base change. Pulling evaluation back to that open and composing
with its structure map gives the geometric argument formulated in
`PointedEvaluationStatement`.
