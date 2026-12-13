# Cartan word symbols and derivatives on the ρ-cover

Suppose \(L\) is a real linear equivalence from a normed space \(F\) to the
Cartan Lie algebra of the norm-one group. On an open neighborhood \(V\) of
zero in \(F\), suppose
\[
  f(x\widetilde{\exp}(Ly))=c\,m(y)
\]
for a complex constant \(c\) and a smooth section of germs \(m\), evaluated
at each base point. `RealReductiveGroup.rhoCover_section_derivatives` proves
smoothness in the lifted exponential chart at \(x\). For each real word \(w\)
it also gives
\[
  \partial_{Lw} f(x)=c\,(\operatorname{wordSymbol}(w)\cdot m)(0).
\]
Here \(Lw\) means that \(L\) is applied to every letter. The symbol acts by
constant-coefficient differentiation as in `SmoothCartesianSection`.

This change of coordinates relates the lifted word convention to the Cartan
operators used in Wallach, *Real Reductive Groups I* (1988), §7.4.6 (1),
printed p. 247, and §7.A.4.2, printed pp. 278–280. It is local on the cover,
so it does not require the half sum of positive roots to be integral on the
base Cartan subgroup.

The proof composes the section evaluation with \(L^{-1}\), continuous by
finite dimensionality of its domain. The local equality then gives smoothness
at zero. For the word identity, induction proves the equality at every
\(y\in V\). With a new initial letter \(v\), the lifted curve at the point
indexed by \(y\) is the curve indexed by \(y+tv\), by linearity and the
addition law of the lifted exponential. It stays in the chart domain for
small \(t\). Differentiate the induction hypothesis along this line using
`fderiv_sectionEvaluation`, which identifies the derivative with the action
of the generator \(1\otimes v\). Multiplication of symbols gives the new
word action. Finally set \(y=0\).
