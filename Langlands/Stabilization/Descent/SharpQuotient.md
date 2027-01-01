# Construction of the auxiliary dual torus at inertia

This is a group-theoretic construction of the complex points in the
auxiliary diagram of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.6.5, pp. 846–847. It uses the coordinates of
`SharpInertia`. No topology or algebraic structure on this quotient is
asserted.

For an inertia diagram \(D\), let \(A_0\) be the first torus of the
descent complex, \(A\) the covering torus and \(B\) the adjoint torus.
`InertiaDiagram.sharp` constructs
\[
 Z=(A_0\times A)/\{(qk(a),a/\tau a):a\in A\}.
\]
The two maps are \(h(x)=[x,1]\) and \(j(y)=[1,y^{-1}]\). Thus
\(h(x)=j(y)\) is precisely membership of \((x,y)\) in the displayed
subgroup. The differential \([x,y]\mapsto d_0(x)/pk(y)\) descends by the
formula for \(d_0q\) and the compatibility of \(k\) with the twist.
Equivariance preserves the subgroup, so the two coordinate actions
induce an inertia action. The action laws are checked on representatives.

For any presentation `S` satisfying `D.Sharp`, `Sharp.onto` obtains
surjectivity of \(d:Z\to B\) from \(dj=pk\). `Sharp.central_iff` proves
\[
 \ker d=hq(\ker p)\,j(\ker(pk)).
\]
Indeed, in \(h(q(u))j(y)\), choose \(b\) with \(pk(b)=p(u)\). Moving
\(qk(b)\) to the second factor leaves \(u/k(b)\) in \(\ker p\).
The twist preserves this centre by conjugation in the matrix L-group,
so the first factor has trivial differential. The second must then
lie in the kernel as well. The same differential calculation gives
the converse.

`Sharp.unramified` consequently proves that inertia fixes \(\ker d\)
pointwise if it fixes \(\ker(pk)\) pointwise. Triviality on \(\ker p\)
is part of the inertia diagram. This supplies the hypothesis used in
`Edges.inertia_iff_lift` to test a chosen lift.
