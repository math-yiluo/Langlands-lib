# The third character test at inertia

`InertiaDiagram.Sharp` encodes the auxiliary dual torus in the right column
of the diagram in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, VII.6.5, pp. 846–847. Write \(A_0\) for the first
quotient torus `R.A`, \(A\) for the covering torus, and \(B\) for the
adjoint torus. The auxiliary torus \(Z\) receives \(h:A_0\to Z\) and
\(j:A\to Z\), with differential \(d:Z\to B\). The quotient map on the
product is \((x,y)\mapsto h(x)/j(y)\). Its surjectivity and the equation

\[
 h(x)=j(y)\quad\Longleftrightarrow\quad
 (x,y)=(q(k(a)),a/\tau(a))\quad\text{for some }a\in A
\]

are explicit hypotheses, as are compatibility with the inertia actions
and the differentials.

`Sharp.toSharp` applies \(h\) to the cochain and leaves the second entry
unchanged. It takes total boundaries to boundaries. `Sharp.mem_range_iff`
proves that its kernel is the image of the fixed cosets under the map
\(\varphi\) specified on representatives. The argument works in the
ambient quotients of cochain pairs. A covering pair maps to a boundary
at \(j(a)\). Conversely, write a witness to triviality as \(h(u)j(a)\).
After removing the boundary of \(u\), the remaining pair has second entry
\(p(k(a))\). The displayed relation gives a covering lift at every inertia
element and proves that the coset of \(a\) is fixed. These pointwise
lifts are only used to evaluate \(\varphi\).

`DescentCharacterFibre.Edges.inertia_iff` specializes exactness to each
outside place and each parameter. The additional assertion
`inertia_iff_lift` assumes inertia acts trivially on \(\ker d\). Then
any chosen preimage \(z\) of the second entry tests the class, since two
such preimages differ by an inertia-fixed element. The first cochain in
\(Z\) must equal \(w\mapsto z^{-1}w(z)\). This argument neither requires
nor supplies a global lift with prescribed local conditions. Identifying
this test with triviality on integral group points uses local duality and
the unramified character criterion separately.
