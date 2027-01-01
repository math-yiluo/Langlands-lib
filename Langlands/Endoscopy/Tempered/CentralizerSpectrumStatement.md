# Spectra of semisimple matrices with abelian Lie centralizer

Let \(A\) be a semisimple square matrix over an algebraically closed field
of characteristic zero, with any finite index set. The proposition
`Langlands.Endoscopy.Tempered.CentralizerSpectrumStatement` gives two
criteria for the characteristic polynomial of \(A\).

* If any two matrices commuting with \(A\) commute with one another,
  the polynomial is separable.
* Let \(J\) be invertible, symmetric or skew-symmetric, and assume
  \(A^tJ+JA=0\). Suppose any two matrices commuting with \(A\) and
  satisfying the same skew-adjointness equation commute with one
  another. Then the polynomial is separable or has the form
  \(X^2p\) with \(p\) separable and \(p(0)\ne0\). The second alternative
  requires even dimension and \(J^t\ne -J\).

This is a linear algebra criterion for the spectral hypotheses in
`ClassicalFibersStatement`. Its purpose is to relate regular toral orbits
to the invariant fibers used in the local character expansion of
AGIKMS, Appendix D.4, pp. 188–189. The criterion is derived here for
matrix Lie centralizers. Applying it to a group scheme requires separate
identifications of the Lie algebra and of the centralizer.
