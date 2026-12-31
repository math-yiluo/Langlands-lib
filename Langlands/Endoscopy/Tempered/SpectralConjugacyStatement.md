# Conjugacy for a separable spectrum or an orthogonal double zero

`Langlands.Endoscopy.Tempered.SpectralConjugacyStatement` concerns two
matrices \(A,B\) of the same finite size over an algebraically closed
field of characteristic zero, with common characteristic polynomial \(q\).
Assume either of the following conditions.

* The polynomial \(q\) is separable.
* Both matrices are skew-adjoint for one nondegenerate symmetric form
  \(J\), and \(q=X^2p\) with \(p\) separable and \(p(0)\ne 0\).

Both operators are semisimple, and there is an invertible matrix \(U\)
such that \(UA=BU\).

This is a linear algebra lemma derived for the ordinary Lie algebra
comparison in the local character expansion used in AGIKMS, Appendix
D.4, pp. 188–189. A regular toral element in even orthogonal type can
have one vanishing coordinate, which contributes two copies of zero to
the defining representation. The second condition addresses this
possibility. The conclusion is conjugacy in the general linear group
over the given algebraically closed field. Preserving the form and
controlling the determinant are separate questions.
