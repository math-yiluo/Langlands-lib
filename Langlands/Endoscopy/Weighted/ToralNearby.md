# Nearby rational representatives in a fixed centralizer torus

Suppose that \(m\) diagonalizes \(x\in\mathfrak m(F)\) with regular
toral coordinates \(X\). `LocalLevi.Diagonalizes.nearby` supplies a
toral chart \(e\) for \(X\) and a precision \(N\). Let \(K/F\) be any
finite unramified stage. Take toral coordinates \(Y\) over \(K^{\rm sep}\)
equivariant for the restriction of the lattice action in \(e\). Write
\(Z\) for \(Y\) transported back to \(F^{\rm sep}\). Suppose that
\(Z-X\) satisfies `ToralJet F N`.

There is a rational Lie vector \(y\) over \(K\) with the following
properties.

* `RealizesDiagonal` means that its geometric value, viewed over
  \(F^{\rm sep}\), is carried by \(\operatorname{Ad}(m)\) to the
  diagonal vector of \(Z\).
* After mapping into the ambient Lie algebra, \(x_K\) and \(y\) have
  exactly the same set of integral conjugates in the sense of
  `SameIntegralLocus`. The comparison uses the same \(g\in G(K)\)
  for both tests.

Use the torus representing the centralizer of \(x\) in \(M\). Conjugation
by \(m\) identifies it geometrically with the pinned torus and induces
the chart \(e\). The resulting linear map `chartVector` takes \(X\) to
the geometric value of \(x\). Its values commute. Indeed, over \(F\)
each tangent vector of a commutative group belongs to the tangent
centralizer of every other one. The differential of the adjoint action
therefore gives zero bracket. This passes to the separable closure by
scalar extension and to both \(M\) and \(G\) by functoriality.

Apply `LocalModel.toral_stability` to the linear map into the ambient
Lie algebra. Its value at \(X\) has toral centralizer by regularity.
The resulting precision works for the rational vector obtained by
`toralCoordinate.descend` at \(Z\), using the assumed equivariance of
\(Y\). The identity for conjugating `chartVector` gives the first
property, and the stability bound gives the second.
