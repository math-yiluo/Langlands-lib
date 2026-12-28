# Compact open subgroups for a transverse slice

Let \(F\) be a field with a ring topology and let \(V\) be a
finite-dimensional \(F\)-space with its module topology. Write
\(V=T\oplus W\). Suppose \(t^n\to0\) in \(F\) and \(g\) is a linear
automorphism of \(V\) such that \(g^{-1}T\subseteq T\) and
\[
  g^{-1}b_i=t^{m_i}b_i,\qquad m_i\in\mathbb N,
\]
on a basis of \(W\).

`SliceLevelsStatement` asserts that each compact open additive subgroup
\(L\) contains a compact open additive subgroup \(M\) with the following
properties. There are compact open additive subgroups \(E,E'\) containing
\(M\), with \(gE=E'\), and a finite set \(s\subseteq T\) such that each
\(x\in E\) has \(y-x\in M\) for some \(y\in s\).

This is a linear step in the descent criterion of `SliceDescent`.
In the Lie algebra application \(T\) is the tangent space to an orbit,
and \(W\) is a complement with nonpositive weights for the triple.
The finite set lets one impose displacement conditions in just finitely
many tangent directions while keeping one common period \(M\).
