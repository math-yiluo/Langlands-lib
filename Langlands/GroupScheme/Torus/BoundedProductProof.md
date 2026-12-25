# The product formula for the values of weight vectors

`boundedProduct` proves `BoundedProductStatement`, which is stated in
`Langlands.GroupScheme.Torus.BoundedProduct`.

The private lemma `eval_weight` evaluates the translate of a point on a
function of weight $m$. If $x\in A$ lies in the component of weight $m$ for
the coaction grading, then for every point $g\colon A\to C$ and character
$t\colon M\to C^\times$
$$
  (t\cdot g)(x)=g(x)\,t(m).
$$
It rewrites the action with `act_eq_coaction_evaluate`. Since $x$ is
homogeneous, its coaction is the single term of degree $m$ with coefficient
$x$, and `evaluate_single` gives the formula.

Let $n=|I|$ and fix a function $x$ of weight $m$. Applying `eval_weight` to
both sides shows
$$
  \big(((\textstyle\prod_i t_i)\cdot g)(x)\big)^n
      = \prod_i (t_i^n\cdot g)(x),
$$
because both sides equal $g(x)^n\big(\prod_i t_i(m)\big)^n$. The right side
lies in $B$: each factor does by hypothesis, and $B$ is a subring. The root
hypothesis on $B$ then puts $((\prod_i t_i)\cdot g)(x)$ in $B$.

For an arbitrary $z\in A$, the coaction is a grading (`isGrading_coaction`),
so `sum_projection` writes $z$ as the finite sum of its homogeneous
components, each of which is homogeneous by `projection_mem`. The value of
the translate on $z$ is the sum of its values on these components. Each of
them lies in $B$ by the previous paragraph, so their sum does too.
