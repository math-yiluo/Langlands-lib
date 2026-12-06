# Integral topological cohomology on a Harris level

Fix a small Harris CM level \(U\) and a complex uniformization \(u\) of
the tower, with its embedding and homeomorphisms. Use the embedding to
form the complex points \(X_U(\mathbb C)\). For the algebraic
representation \(\rho\), the prime \(p\), and the coefficient
construction data, write \(R=\texttt{HarrisCoefficientIntegers}\ K\ p\)
and \(T=\texttt{cmHarrisComplexTopologicalCoefficientSystem}\) for the
analytic inverse images of the torsion stages on \(X_U(\mathbb C)\).
The integral sheaf
`cmHarrisTopologicalIntegralCoefficientSheaf` is \(\varprojlim T\).
In every degree \(i\), `cmHarrisTopologicalIntegralCohomologyLimitIso`
is the isomorphism
\[
H^i(X_U(\mathbb C),\varprojlim T)
  \longrightarrow \varprojlim_r H^i(X_U(\mathbb C),T_r)
\]
of \(R\)-modules induced by the projections of this sheaf limit.
The cohomology is ordinary cohomology on the opens site.

A finite triangulation supplies a vertex-star cover. On each inhabited
intersection of stars, the uniformization supplies a lift of a point
to the relevant quotient copy. The local coefficient trivialization
then identifies every torsion stage with a constant sheaf there. The
integral limit also restricts to a constant sheaf. Constant sheaf
acyclicity applies to all these restrictions. The Čech terms of the
torsion stages are finite because they are reductions of finitely
generated integral cochain terms. These facts give invertibility of
the map induced by the projections of the coefficient sheaf limit.
The map uses only those projections, so its definition is independent
of the choice of finite triangulation.
