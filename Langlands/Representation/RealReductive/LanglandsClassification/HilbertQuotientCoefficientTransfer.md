# Transfer of Hilbert coefficients through a Harish-Chandra quotient

`HilbertQuotientCoefficientTransferStatement` concerns two admissible Hilbert
representations whose maximal compact actions preserve the inner product.
Suppose \(q_1\) and \(q_2\) intertwine their Harish-Chandra modules with a common
module, \(q_1\) is surjective, and a Harish-Chandra vector \(y_1\) is orthogonal
to \(\ker q_1\). There is a Harish-Chandra vector \(y_2\) in the second
representation such that for every pair \(x_1,x_2\) with \(q_1x_1=q_2x_2\) and
every \(g\in G\),
\[
  \langle y_1,\pi_1(g)x_1\rangle=\langle y_2,\pi_2(g)x_2\rangle .
\]

In `hilbertQuotientCoefficientTransfer`, the functional
\(\langle y_1,\cdot\rangle\) descends along \(q_1\). Let \(S\) be the span of the
compact orbit of \(y_1\) and let \(A=S^\perp\cap X_1\), where \(X_1\) is the
first Harish-Chandra space. Orthogonal projection to the finite-dimensional
space \(S\) shows that \(A\) has finite codimension. Unitarity makes \(A\)
compact-stable. The descended functional vanishes on \(q_1(A)\). Its pullback
along \(q_2\) therefore vanishes on the compact-stable finite-codimension
subspace \(q_2^{-1}(q_1(A))\). `compactFiniteFunctionals` gives \(y_2\) from
this pullback. `commonQuotientCoefficientEquality` extends equality of the
pairings to equality of the group coefficients.

The functional representation uses the closure identity in Knapp,
*Representation Theory of Semisimple Groups* (1986), Corollary 8.10,
printed p. 212. The extension to group coefficients uses the analytic
determination argument of Wallach, *Real Reductive Groups I* (1988),
Theorem 3.4.11, printed pp. 85–86, applied to the common quotient relation.
