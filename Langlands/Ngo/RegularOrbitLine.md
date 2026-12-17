# Specialization on the affine line

`Langlands.Ngo.polynomial_points_cofinite` is an auxiliary specialization
lemma for polynomial families in the regular orbit argument. Let \(K\)
be an algebraically closed field, \(f:\operatorname{Spec} K[X]\to Y\)
a scheme morphism and \(U\subseteq Y\) open. If the point at some
\(a\in K\) maps into \(U\), then so do the points at all but finitely
many \(c\in K\).

The given value at \(a\) makes the open preimage nonempty. By the basic
open basis for the prime spectrum, the preimage contains \(D(p)\) for
some nonzero polynomial \(p\). The kernel of evaluation at \(c\) belongs
to \(D(p)\) whenever \(p(c)\ne 0\). The roots of \(p\) therefore form a
finite set containing all exceptions.
