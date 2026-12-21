# Contraction modulo the lattice of infinitesimal isometries

Let \(G\) be the split symplectic or split odd special orthogonal group
over a valued field \(F\) of characteristic zero. Let \(\Lambda\) be the
`SplitBC` model lattice in its defining representation. The additive
subgroup `lieModel` is
\[
 L=\{x\in\mathfrak g(F)\mid x\Lambda\subseteq\Lambda\}.
\]
Here \(\mathfrak g\) consists of matrices skew for the defining Gram
matrix and the action is conjugation.

`SplitNilContractionStatement` takes any nonzero integral \(p\in F\)
and any nilpotent \(x\in L\). It gives one \(g\in G(F)\) with
\(p^{-1}\operatorname{Ad}(g)x\in L\) such that, for every \(r\in L\),
there are \(u,y\in\mathfrak g(F)\) satisfying
\[
 u-\operatorname{Ad}(g^{-1})r\in L,\qquad u=yx-xy.
\]

This is an algebraic ingredient for descent on the nilpotent cone
in the local expansion argument motivated by AGIKMS, Appendix D.4,
pp. 188–189. When powers of \(p\) tend to zero, the first condition
decreases the scale and the second gives tangent directions for
lattice averaging. The statement itself requires only integrality of
the nonzero scalar.
