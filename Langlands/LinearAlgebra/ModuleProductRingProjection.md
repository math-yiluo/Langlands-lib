# Projection to a factor of a product ring

Let \(A=\prod_i R_i\) be a product of commutative rings and let
\(B=R_j\) with the evaluation homomorphism \(A\to B\). For an \(A\)-module
\(M\), the map

\[
B\otimes_A M\longrightarrow\operatorname{Hom}_A(B,M),
\qquad b\otimes m\longmapsto
\bigl(t\longmapsto\operatorname{single}_j(tb)\,m\bigr)
\]

is \(B\)-linear, where \(\operatorname{single}_j\) inserts an entry in
coordinate \(j\) and sets every other entry to zero. The \(B\)-action on
the Hom module is by precomposition with multiplication. The inverse sends
\(g\) to \(1\otimes g(1)\). The tensor relation gives
\(1\otimes\operatorname{single}_j(b)m=b\otimes m\), and \(A\)-linearity gives
\(g(b)=\operatorname{single}_j(b)g(1)\).

`extendScalarsIsoCoextendScalars` assembles these maps into a natural
isomorphism. Transport of the restriction–coextension adjunction gives
`restrictScalarsAdjExtendScalars`. In particular, tensor extension along
evaluation preserves limits as well as colimits.
