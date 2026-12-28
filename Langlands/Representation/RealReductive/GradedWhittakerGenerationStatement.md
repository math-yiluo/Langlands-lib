# Generation for a graded Lie action

`GradedWhittakerGeneration` gives a criterion in terms of a Lie algebra
action for the generation property of `FilteredWhittakerGeneration`.
Let \(A\) be a real Lie algebra action on a complex vector space \(V\)
by complex-linear operators. Take an element \(D\) of the Lie algebra and
call the real eigenspace of \(\operatorname{ad}D\) at the integer \(k\)
the space of weight \(k\). Suppose that

* \(X_i\) have positive integer weights \(w_i\) in nondecreasing order
  and span each positive integer weight space over \(\mathbb R\) using
  the indices of that weight,
* \(\psi\) is a real-linear complex-valued form vanishing in all integer
  weights greater than one, and
* \(Y_i\) have weights \(1-w_i\), with \(\psi([X_i,Y_i])\ne 0\)
  and \(\psi([X_j,Y_i])=0\) for \(j>i\).

The hypotheses concern only integer weights. No decomposition of the
whole Lie algebra into eigenspaces is assumed. On the sum of the positive
integer weight spaces the restriction of \(\psi\) is a character since
bracketing adds weights.

Write \(N_i=A(X_i)-\psi(X_i)I\). Let \(U\) be an invariant complex
subspace and \(S\) any complex subspace stable under all \(A(Y_i)\)
and containing every vector of \(U\) killed by all \(N_i\).
Then \(S\) contains every \(v\in U\) for which there exists an integer
\(m\) such that
\[
 N_{i_1}\cdots N_{i_s}v=0
 \quad\text{whenever}\quad \sum_{a=1}^s w_{i_a}>m .
\]
The empty word acts by the identity.

The internal reduction uses the subspaces \(F_m\) of vectors satisfying
this word condition in \(U\). Commuting the last letter past \(A(Z)\)
for homogeneous \(Z\) of weight \(k\le0\) shows that \(A(Z)\) raises
the filtration by at most \(1-k\). Normalize \(A(Y_i)\) by dividing by
\(\psi([X_i,Y_i])\). The bracket hypotheses give the triangular
commutator identities for the normalized operators. This accounts for
the algebraic passage from the word bounds of determinant moments to
ordinary Whittaker vectors, provided the indicated graded action and
subspaces are available.
