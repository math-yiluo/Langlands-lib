# Adapting a translated basis to stable distributions

Arthur, *A stable trace formula III*, §3, pp. 27–28 and 35–36, uses
parabolic vanishing and instability in the central case of (3.5).
Here is a linear algebra construction for using that argument on
the source when the available information about the output germ is
membership in the sum of the induced and stable subspaces.

Let \(b\) be a basis indexed by a finite set \(J\), let \(s\) consist
of the parabolic labels, and let \(S\) be the set of stable vectors
in the same fibre. `extend_along` constructs a basis \(a\), with the
same indices, such that

\[
 a_j=b_j\quad(j\in s),\qquad
 S\subseteq\operatorname{span}_{\mathbb C}
 \{a_j:j\in s\ \text{or}\ a_j\in S\}.
\]

First extend the linearly independent set \(b(s)\) inside \(b(s)\cup S\)
until it spans this union. Complete the resulting set to a basis.
The equivalence of basis index sets followed by a permutation places
each \(b_j\) for \(j\in s\) at its original index. Every vector added
in the first extension belongs to \(S\), giving the span inclusion.
This works even when the stable and induced spaces intersect.

`TranslatedUnipotent.adapt` performs this construction separately
over each specified singleton semisimple fibre. It preserves the lifts,
centres and parabolic vectors. The choice of complementary vectors is
auxiliary and carries no assertion of translation covariance or
identification with a particular endoscopic basis. `adapt_span`
is the inclusion above for the stable dual of the given source.

The parabolic kernels are unchanged by `adapt_par`. The full kernels
are independent of the basis by `mem_doubleZeroSpace`, and intersecting
the parabolic kernels with the stable-row kernel gives the same unstable
restriction. Taking the intersections over height slices gives the three
equalities for compact tests. `InductionTable.adapt` retains all lower
bases and Levi data, since the covering identities and induced span
only use the ambient parabolic vectors.
