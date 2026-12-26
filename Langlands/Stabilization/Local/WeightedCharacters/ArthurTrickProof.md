# Proof of Arthur's argument

`arthurTrick` proves `ArthurTrickStatement`, Mœglin–Waldspurger
X.4.5(ii), pp. 1195–1196, including the final remark. It uses the
theorems `compactComparison`, `relevantDescent` (X.4.4(i)),
`nonrelevantDescent` (X.4.4(ii)) and `geometricStabilization`
(X.4.5(i)). The proof has two steps.

## Comparison on the generators

`ArthurTerm.eq` compares the two evaluation functions case by case.

* On the diagonal the sum has a single term. Its weight is one and the
  stable trace composed with projection is the transferred trace.
* In the proper tempered case, `compactComparison` gives zero for the
  ordinary invariant character at the top. `tempered_stable` applies the
  same vanishing at each auxiliary node above the inducing node.
  Well-founded induction on dimension and `subtract_step` propagate
  vanishing through the endoscopic subtractions, so the entire
  endoscopic sum vanishes.
* For a proper relevant induction, `relevantDescent` (X.4.4(i)) rewrites
  the endoscopic side as the sum over the complementary Levi subgroups
  $L$ of the coefficients $d(L)$ times the integrals of the inducing
  values. For every $L$ the relative split component
  $\mathfrak a_L\cap(\mathfrak a_G)^\perp$ is nonzero: otherwise the
  complementarity equation
  $(\mathfrak a_M\cap\mathfrak a_G^\perp)+(\mathfrak a_L\cap\mathfrak a_G^\perp)
  =\mathfrak a_R\cap\mathfrak a_G^\perp$ would give
  $\mathfrak a_M\cap\mathfrak a_G^\perp=\mathfrak a_R\cap\mathfrak a_G^\perp$,
  contradicting properness. So the geometric hypothesis of the term
  gives the stabilization of the Levi comparison family attached to $L$.
  At each point of the fibre, the identification of the inducing value
  followed by the first conclusion of the second part of
  `geometricStabilization` (X.4.5(i)) at the top Levi replaces the
  endoscopic value by the ordinary one. Pointwise equality passes through
  the integral and the finite sum.
* For a nonrelevant induction, the last conclusion of
  `nonrelevantDescent` (X.4.4(ii)), applied to the expansion of the upper
  values into compatible elliptic blocks, gives that the induced
  endoscopic value is zero, which is the ordinary value of the term.

## Common neighborhood

`ArthurFamily.span_eq` uses induction on membership in the complex span.
At a generator, restrict to its neighborhood and use the two evaluation
formulas and `ArthurTerm.eq`. Addition intersects the two neighborhoods,
and scalar multiplication preserves the identity by linearity. Apply
this result to the decomposition supplied by unitarity of the central
character. Extract an open neighborhood from the neighborhood filter of
the imaginary axis. `matches_iff` translates the result to the two
invariant character evaluations.

Finally each point of the axis in the closure of the regular locus has
a regular point in the intersection of this neighborhood with both
local constancy neighborhoods. Transport the comparison there back to
the given axis point.
