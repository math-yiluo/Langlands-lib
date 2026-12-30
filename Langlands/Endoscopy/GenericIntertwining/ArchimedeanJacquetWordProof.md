# Bounds for zero Levi derivative words

`jacquetWordBounds` proves `JacquetWordBounds`. Start with the smooth
continuity estimate for $ω$, using a continuous seminorm $q$ and a finite
set $S$ of derivative words. For $D_w$ use the same $q$ and replace each
$t$ in $S$ by $t \mathbin{++} w$. The append identity gives the bound,
and appending the fixed word is injective. For a linear combination take
unions of the word sets and add the nonnegative bounds after scaling by
absolute values. This gives continuity on the entire span.

For the two other assertions, induct by appending a single direction $X$.
For the empty word the extension agrees with $ω$ at all section values by
`smooth_eval`. Apply `SmoothWhittaker.continuous_eval` and
`jacquetWeightIntegrability`. For the induction step choose an algebraic
extension $η$ for the shorter word. Write $Y$ for the ambient direction
of $X$ and $θ$ for the given extension for the longer word.
`JacquetWord.append_eval` uses `derivative_one` and the order of composition
of the derivatives to give
$$ θ(F(1))=η((dI(Y)F)(1)). $$
Continuity follows by composition with `continuous_indDerivative`.

Translate the evaluation to $g=n^{-1}c.\mathrm{long}$. By
`indDerivative_translate` the right side becomes
$η((dI(\operatorname{Ad}(g)Y)F)(g))$. Expand in the regular trace basis
by `indDerivative_expand`. The coordinate in position $i$ is an adjoint
coefficient since the regular trace pairing with the $i$th dual vector
gives that coordinate. Multiply the original weight by this coefficient
and apply the induction hypothesis to the corresponding fixed derivative
of the section. Each of the finitely many estimates holds for all
sufficiently large cone levels. Intersect them using `eventually_all` and
sum the integrable functions, keeping the original inverse character.
