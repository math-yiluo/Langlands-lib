# Traces on the zero and positive parts of a simultaneous grading

Suppose two adjoint actions have a common eigenbasis with real degree lists $d$ and $f$. `part_basis` selects the indices at which the first degree satisfies a predicate. The resulting basis spans the corresponding sum of eigenspaces by `mem_eigenSpan_of_ad`. The proof transports the basis along an injective linear map with this sum as its range.

`zero_basis` applies this to a Lie inclusion with range the kernel of the first adjoint action. If the second grading element lifts through the inclusion, its adjoint degrees on the smaller Lie algebra are exactly $f_i$ for $d_i=0$. `trace_positive` computes the real part of the trace of an operator intertwining the second action on the positive part of the first grading. The diagonal entries in the transported basis give `positiveGradeTrace`, the sum of $f_i$ over $d_i>0$.

For the comparison of a Levi bound with an ambient bound, `zero_positive_le` proves
$$
\tfrac12\sum_{d_i=0}\max(f_i,0)+\tfrac12\sum_{d_i>0} f_i
\le \tfrac12\sum_i\max(f_i,0).
$$
Each term satisfies the inequality separately. When $f_i d_i\ge 0$ throughout, each term gives equality, as in `zero_positive_eq`. Finally, if an automorphism takes the first grading element to the second, their ambient positive half sums coincide by transporting the first basis and using basis independence from `IsRealAdBasis.sum_eq`.
