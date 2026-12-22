# Contracting a filtered element

`GradedContractionStatement` gives the algebraic input for descent on
shells in the local character expansion used in AGIKMS Appendix D.4,
pp. 188–189. It combines reduction of isotropic flags with contraction
by diagonal weights. The argument allows a change of coordinates on
the natural module and an arbitrary matrix subring in the new coordinates.

Let a matrix group \(G\) over \(E/F\) act by conjugation on an
\(F\)-subspace \(Y\). Let \(T,C\) be compatible changes of coordinates
on vectors and matrices. In the new coordinates assume the form and
subgroup \(K\) of `IsotropicFlagCoordinates` have line reduction,
nondegeneracy and anisotropic middle. Let \(p\in F^\times\) have distinct
integer powers. Require the subring \(M\) to be stable under multiplication
by \(p\) and to contain the matrices of \(K\). For each axis weighting
\(d\) negated by reversal and zero in the middle, assume that \(M\)
contains its degree projectors and the diagonal with entries \(p^{d_i}\)
is in \(C(G)\) after conjugation by any \(k^{-1}\) for \(k\in K\).

Suppose \(W\) is a direct grading of the natural module, orthogonal
under the transported form except between opposite degrees. Assume
\(x\in Y\) has \(C(x)\in M\), raises the induced filtration by at least
two, and every element of \(Y\) raising it by at least one is some
\([x,y]\) for \(y\in Y\). Then there exists \(g\in G\) with
\(C(p^{-1}\operatorname{Ad}(g)x)\in M\). For each \(s\in Y\) with
\(C(s)\in M\), one has \(C([y,x]-\operatorname{Ad}(g^{-1})s)\in M\)
for some \(y\in Y\).
