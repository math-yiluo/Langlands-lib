# Two matrices of a skew raising operator

Let \(V\) be a finite-dimensional vector space over a characteristic-zero
field \(F\). Let \(B\) be a nondegenerate bilinear form for which
\(B(x,y)=0\) implies \(B(y,x)=0\). Suppose that \(E,H,L\) are skew for
\(B\), that \(E,L\) are nilpotent, and that
\[
 [E,L]=H,\qquad [H,E]=2E,\qquad [H,L]=-2L.
\]
Take any subset \(A\) of \(F\) containing zero and one, closed under
negation and meeting each nonzero square class.

`StringFrameStatement` asserts that some basis \(v\), indexed by
\(\operatorname{Fin}(\dim_F V)\), has
\[
 B(v_i,v_j)\in A,\qquad B(v_i,E v_j)\in A
\]
for every pair of indices. The set \(A\) may be infinite.

This is a linear algebra step for the finiteness of nilpotent orbits used
in local character expansions, as in the coefficient comparison of
AGIKMS, Appendix D.4, pp. 188–189. It follows from the relations of an
\(\mathfrak{sl}_2\) triple by splitting off orthogonal strings. The two
matrices determine the pair \((B,E)\) up to change of basis because \(B\)
is nondegenerate. Thus, when \(F\) has finitely many square classes, a
finite choice of \(A\) gives only finitely many possibilities in fixed
dimension.
