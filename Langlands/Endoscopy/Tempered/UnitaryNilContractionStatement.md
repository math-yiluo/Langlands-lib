# Contraction of nilpotent elements for a unitary group

Let \(F\) be a nonarchimedean local field of characteristic zero and
\(E=F(\sqrt a)\) for a nonsquare \(a\in F^\times\). Use the unitary
group \(G\) and Lie algebra \(Y\) of the signed antidiagonal in dimension
\(n\). Write \(L=Y\cap M_n(\mathcal O_E)\) for the lattice defined by
the spectral norm on \(E\).

`UnitaryNilContractionStatement` asserts that for each \(p\in F^\times\)
whose positive powers tend to zero and each nilpotent \(x\in L\) there
is a single \(g\in G\) such that
\[
  \operatorname{Ad}(g)x\in pL,\qquad
  \operatorname{Ad}(g^{-1})L\subset L+[Y,x].
\]
The second inclusion gives a representative of each inverse translate
modulo \(L\) as a commutator with \(x\).

This is an internal ingredient of descent on shells for the character
expansion used in AGIKMS Appendix D.4, pp. 188–189. It specializes
`GradedContractionStatement` using a rational triple and integral
reduction of isotropic lines for the unitary form.
