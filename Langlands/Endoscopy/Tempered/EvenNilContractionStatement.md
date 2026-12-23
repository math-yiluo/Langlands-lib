# A lattice for contraction in even special orthogonal type

Let \(F\) be a characteristic-zero nonarchimedean local field and
\(d\in F^\times\). Take \(G=\mathrm{evenPoints}(m,d)\), the
determinant-one isometries for the even orthogonal Gram matrix of
Appendix A.3, and its Lie algebra \(Y\).

`EvenNilContractionStatement` gives one compact open additive subgroup
\(L\) of \(Y\) for all the following contractions. Whenever
\(p\in F^\times\) has powers tending to zero and \(x\in L\) is
nilpotent, some \(g\in G\) satisfies
\[
   \operatorname{Ad}(g)x\in pL,\qquad
   \operatorname{Ad}(g^{-1})L\subseteq L+[Y,x].
\]
In the second inclusion a bracket representative modulo \(L\) is
provided separately for each element of the inverse translate.

The assertion is an internal geometric ingredient of shell descent for
the character expansion used in AGIKMS Appendix D.4, pp. 188–189.
It results from applying `GradedContractionStatement` in split
coordinates if \(d\) is a square and in coordinates adapted to the
anisotropic binary norm plane otherwise.
