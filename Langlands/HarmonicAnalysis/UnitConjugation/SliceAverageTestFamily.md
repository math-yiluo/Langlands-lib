# Finite families of tests on a conjugation slice

Let \(U\) be a clopen subset of a closed subalgebra \(B\) whose unit group
preserves \(U\). Assume its conjugation saturation is closed, the
conjugation map from \(A^\times\times U\) is open, and every ambient unit
transporting two slice points belongs to \(B\). For any Schwartz–Bruhat
function \(h\) on \(A\), `SliceAverageTestFamilyStatement` produces finitely
many tests \(b_i\) on \(B\). For each \(g\in A^\times\) there is one
\(m\in B^\times\) and a list of coefficients \(c_i\) such that
\[
  \mathbf 1_U(Y)h(gYg^{-1})=\sum_i c_i b_i(mYm^{-1}) .
\]

In `exists_sliceAverageTestFamily`, the part of the support of \(h\) in the
saturation is compact. Images of compact neighborhoods of the conjugator
coordinate contain open neighborhoods of points in that compact set. A
finite subcover gives a compact set of conjugators that supplies a lift
of each such point. If \(g\) contributes at a point of \(U\), compare its
image with one of these lifts. The transporter condition applied in both
directions shows that \(g\) differs from this compact conjugator on the right
by a unit in \(B\).

On the compact set of conjugators, \(h(gYg^{-1})\) is a Schwartz–Bruhat
function on the product with \(A\). Its finite tensor expansion, restricted to
\(B\) and cut off by \(U\), gives the tests \(b_i\). Right multiplication
of the conjugator by a unit of \(B\) pulls back each of these tests by the
same conjugation. A conjugator whose slice restriction vanishes has zero
coefficients.

The conclusion serves the Fourier support argument of Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*, AMS, 1999,
Lemmas 6.7 and 6.8, printed p. 40. The finite tensor expansion gives the
finite family after the compact lifting step.
