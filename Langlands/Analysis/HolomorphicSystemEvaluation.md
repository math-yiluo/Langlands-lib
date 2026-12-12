# Evaluation on a finite-dimensional family of solutions

Casselman and Miličić use evaluation on the space of solutions in
Appendix A.1 of *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Mathematical Journal 49 (1982), 869–930.
The evaluation operators inherit both holomorphy and growth estimates
from the solutions they evaluate.

`restrictedSystemEvaluation` evaluates a family of solutions indexed
linearly by a finite-dimensional complex normed space. On the solution
domain, Lean decomposes evaluation into rank-one operators given by
basis evaluations and their coordinate functionals. Each basis evaluation
is differentiable because it solves the system.
`differentiableOn_continuousLinearMap_of_apply` abstracts the finite-basis
argument to operator-valued functions with differentiable vector evaluations.

For evaluation along a segment, the vector-valued Grönwall bound applies
to every solution in the family. Lean bounds its initial value by the
operator norm of initial evaluation and then takes the operator norm at
the other end of the segment. On the logarithmic domain with uniformly
bounded coefficients, the distance from a fixed point is at most
\(\sum_i|\operatorname{Re}w_i|\) plus a constant on the imaginary strip.
This yields `HasLogarithmicExponentialGrowth` for the evaluation operators.
