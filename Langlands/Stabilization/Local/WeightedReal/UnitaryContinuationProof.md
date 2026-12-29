# Continuation of unitary chamber identifications

`unitaryContinuation` proves `UnitaryContinuationStatement` by removing
poles on the imaginary axis and applying two density arguments. Write
\(j(x)=i e(x)\) and \(U=j^{-1}(D)\). This set is open by continuity of
\(j\). It is dense because the regular imaginary parameters are dense in
real coordinates and \(e\) is a homeomorphism.

## Extending the norm identity

Fix a chamber \(S\). The given identification \(M_S(0)\) makes \(K_S\)
finite-dimensional, so the space of operators from \(H\) to \(K_S\) is
also finite-dimensional. For \(x\in U\), the operator \(F_S(j(x))\)
agrees with \(M_S(x)\) and has norm at most one. Surjectivity of \(e\)
gives this bound at every regular imaginary point. Apply `axisRemovable`
with this bound and compose with \(e\) to obtain the real analytic family
\[
  G_S(x) = (\mathtt{axisExtension}\ F_S\ D)(j(x)).
\]
It agrees with \(M_S\) on \(U\) as a family of operators.

For each \(z\in H\), the continuous function \(x\mapsto\|G_S(x)z\|\)
equals \(\|z\|\) on the dense set \(U\), hence everywhere. Thus every
\(G_S(x)\) is an isometry. The given identifications imply
\(\dim H=\dim K_S\), so injectivity gives surjectivity. Let \(N_S(x)\)
be the resulting unitary identification. Evaluation at \(z\) is continuous
and real linear on the operator space, so \(x\mapsto N_S(x)z\) is real
analytic.

## Extending the transition identity

Let \(S,T\) be adjacent along \(v\), and fix \(u\in K_T\). Since the inverse
of a unitary is its adjoint and the adjoint depends continuously on the
operator, \(f(x)=N_S(x)N_T(x)^{-1}u\) is continuous.

Suppose \(x(v)=y(v)\). A common translation preserves this equality,
\[
  (x+t)(v)=x(v)+t(v)=y(v)+t(v)=(y+t)(v).
\]
The sets of \(t\) making \(x+t\) and \(y+t\) regular are both dense open,
so their intersection is dense. There `TransitionsOn` for \(M\) and the
agreement on \(U\) give \(f(x+t)=f(y+t)\). Continuity extends this equality
to \(t=0\). Since \(u\) was arbitrary, the transitions agree as unitary maps.
This proves `RankOneTransitions` even when the whole fiber of \(x(v)\)
misses \(U\).
