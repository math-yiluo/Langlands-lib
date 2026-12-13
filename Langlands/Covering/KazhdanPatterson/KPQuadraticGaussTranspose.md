# Bounding a transpose on torus evaluations by a common operator

`finrank_range_le_of_torusEvaluation_factor` is the linear algebra step that
passes from formulas for individual torus evaluations to a rank bound for
the entire map $T$ on dual inducing spaces. It applies when every image of a
torus evaluation under $T$ factors through the same endomorphism $M$ of the
source inducing space. The linear form applied after $M$ may vary with the
evaluation point.

The formula `eq_sum_torusEvaluationDual` writes every element of the domain
as a finite linear combination of evaluations. Thus the range of $T$ lies
in the range of the dual map of $M$. The inducing space is finite dimensional,
so the dual map has the same rank as $M$.
