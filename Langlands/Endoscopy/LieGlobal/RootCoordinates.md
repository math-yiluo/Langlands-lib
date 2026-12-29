# Detecting an omitted simple root in Lie coordinates

Let \(G\) be connected reductive over a field \(k\), \(T\) a maximal split torus
with inclusion \(i\), and \(\nu\) generic for the relative roots. Give the set
\(\Delta\) of simple relative roots a finite enumeration. For
\(d:\Delta\to\mathbb N\), `rootSum` is the character
\(\sum_{\alpha\in\Delta}d(\alpha)\alpha\).

`RootCoordinatesStatement` asserts the existence of a basis \(b_l\) of the
rational Lie algebra consisting of weight vectors, with characters \(w_l\)
and tuples \(m_l:\Delta\to\mathbb N\) such that either \(w_l\) or \(-w_l\)
equals `rootSum` of \(m_l\). For each \(\alpha\in\Delta\), let \(P_\alpha\)
be the standard parabolic for \(\Delta\setminus\{\alpha\}\). If \(X\) lies
outside its Lie algebra then some \(l\) satisfies

\[
  b_l^*(X)\ne 0,\qquad m_l(\alpha)>0,\qquad
  -w_l=\sum_{\beta\in\Delta}m_l(\beta)\beta .
\]

The Lie algebra membership test uses the actual point of the identity
kernel over the dual numbers. The assertion includes the zero weight, repeated
weights and the case of an empty set of simple roots.

This is the algebraic implication in J.-L. Waldspurger, *Le lemme fondamental
implique le transfert* (1997), §10.8, pp. 221–222, leading to (2).
The paper groups vectors by their negative root components. Choosing a basis
in each weight space detects a nonzero component by a single coordinate.
This formulation works over a field without number-field or test-function
hypotheses. It starts from exclusion from the parabolic Lie algebra.
