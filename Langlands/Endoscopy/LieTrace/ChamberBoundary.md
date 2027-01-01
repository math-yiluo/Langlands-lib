# Boundary tests for a chamber hull

`ChamberBoundaryStatement` is an internal geometric criterion motivated by
J. Arthur, *A local trace formula* (1991), Lemma 3.1 and §5, pp. 37–39.
The second part isolates a way to use approximate inequalities in the
comparison leading to (5.9). It makes no claim about realization by
functions on a group.

Let \(R\) be a finite Euclidean root set with Levi space \(a\) and
positive orthogonal set \(Y\). Let \(y_Q\) denote the orthogonal
projection of \(Y_Q\) to the relative space. Assume that each \(y_Q\)
has nonnegative pairing with every simple restricted root of \(Q\).
Fix a parabolic \(P\) of Levi \(a\) and a point \(z\) in the relative
space with \(\langle\alpha,z\rangle\ge 0\) for all \(\alpha\in P\).
Write \(x_i\) for the coordinates of \(y_P-z\) in the basis of simple
restricted roots of \(P\). Then \(z\) belongs to the convex hull of all
\(y_Q\) if and only if every \(x_i\) is nonnegative. This includes
points on the walls of the chamber.

For a second test take a finite linearly independent family \((b_j)\) in
a real inner product space with pairwise nonpositive inner products for
distinct indices. Take real families \(c_j,s_j\) and \(\delta\ge 0\).
Assume every \(x_i\) occurs among the \(c_j\), and \(s_j\ge c_j-\delta\)
for every \(j\). Put \(v=\sum_k c_k b_k\). For each \(j\) assume either

* \(s_j=c_j=x_i\) for some \(i\), or
* \(\langle b_j,v\rangle\ge\delta\langle b_j,b_j\rangle\).

Then the same hull membership is equivalent to \(s_j\ge 0\) for all \(j\).
The hypotheses allow extra indices and repetitions of the coordinate
values. Only a one-sided estimate on the error is required.
