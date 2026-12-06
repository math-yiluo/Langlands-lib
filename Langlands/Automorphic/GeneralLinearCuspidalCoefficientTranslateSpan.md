# Compact averages of all archimedean translates of a cuspidal coefficient

`GeneralLinearCuspidalCoefficientTranslateSpanStatement` concerns a cuspidal
realization of \(\mathrm{GL}_{r+1}\) with trivial action of the positive split
centre. Fix a represented coefficient \(v\) and a continuous weight \(w\) on the
standard infinite compact subgroup \(K_\infty\) whose left translates span a
finite-dimensional space. Then there is one finite-dimensional subspace \(E\) of
the realization with the following property. For every archimedean point \(a\)
there is a coefficient \(v_a \in E\) with
\[
  v_a(g) = \int_{K_\infty} w(k)\, v(g\, k\, a)\, dk
\]
for every adelic point \(g\). Here \(dk\) is the probability Haar measure, and
the Lean statement writes the point \(k\,a\) as
`compactParameter F r k * archimedeanAdelicHom F r a`.

`GeneralLinearCuspidalCoefficientCompactTranslateStatement` gives such a
coefficient for each single \(a\). The point of this module is that one
finite-dimensional subspace contains all of them.

## Proof

The helper lemmas compute the values of a realized vector after the finite
adelic and compact actions: the action is right translation by the
corresponding scheme point. They also record that a realized vector is
determined by its values and that its value function is continuous. Finite
adelic scheme points commute with archimedean scheme points.

Let \(W\) be the span of the left translates of \(w\). It is finite-dimensional,
and each of its elements again has finite-dimensional translation orbit. For an
archimedean point \(a\) and \(u \in W\), let \(X_a(u)\) be the coefficient that
the compact translate statement gives for the weight \(u\). Its values are the
\(u\)-weighted averages of the translates of \(v\) by \(k\,a\), so \(X_a\) is linear
in \(u\), because a realized vector is determined by its values.

Let \(L\) be an open compact subgroup of the finite adeles fixing \(v\). Every
\(X_a(u)\) is fixed by \(L\), since finite points commute with the archimedean
points \(k\,a\). Left invariance of Haar measure on \(K_\infty\) shows that
\(X_a\) intertwines the left regular action on \(W\) with the compact action of
the realization: \(X_a(\lambda(k_0)u) = R(k_0)X_a(u)\).

Transport the representation of \(K_\infty\) on \(W\) to a representation
\(\sigma\) on coordinate space along a basis of \(W\). Then \(X_a\) composed with
the coordinate isomorphism lies in the joint multiplicity space of the finite
and compact actions for the level \(L\) and the type \(\sigma\). This space is
finite-dimensional by joint admissibility of the realization, and it does not
depend on \(a\). Take \(E\) to be the image of this space under evaluation at the
coordinates of \(w\). It is finite-dimensional, and it contains \(X_a(w)\) for
every \(a\).
