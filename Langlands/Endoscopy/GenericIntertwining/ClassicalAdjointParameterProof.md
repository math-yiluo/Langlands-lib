# Proof of the archimedean classical adjoint parameter statement

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameterProof`
proves `Langlands.Endoscopy.GenericIntertwining.classicalAdjointParameter :
ClassicalAdjointParameterStatement`, the statement of
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`. For a
continuous cocycle `φ` of `G` in the dual Levi with its twist and form
character `η`, the adjoint action on the dual Lie algebra
is a continuous representation, the elements where `η` is trivial act
semisimply when the cocycle is a twist of a bounded cocycle by characters of
the restricted weights, and at every `w` there is a classical matrix model whose
torus is the diagonal of `φ w` after conjugation into upper triangular form
by an element of the dual Levi subgroup. In the application `G` is the Weil
group of `ℝ` or `ℂ` and the cocycle comes from an admissible L-parameter.
The proof works without admissibility. This is the matrix form
of the dual-side input to the proof in Appendix A.6 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, pp. 151–156).

The proof is one line, combining two results:

* `ClassicalAdjoint.classicalAdjointParameter_of_triangularizable`
  (`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAssembly`) proves
  the statement from the property `Triangularizable L` for every standard Levi
  datum `L`. It builds the adjoint representation and its identification with
  the dual Lie algebra (`ClassicalAdjointAlgebra`), its semisimplicity
  (`ClassicalAdjointSemisimple`), and the matrix model with its pinned root
  vectors, torus and diagonal (`ClassicalAdjointModel`, `ClassicalAdjointRoots`)
  in the coordinates conjugated by a triangularizing element.
* `ClassicalAdjoint.triangularizable`
  (`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTriangular`) proves
  `Triangularizable L` for every `L`: an element of the dual group that is
  block diagonal for the restricted weights is conjugate to an upper triangular
  matrix by a block diagonal element of the dual group. For the orthogonal and
  symplectic dual groups this is an induction on the dimension using isotropic
  eigenvectors (`ClassicalAdjointIsotropic`) and explicit isometries with a
  prescribed isotropic first column (`ClassicalAdjointColumn`), built on the
  linear algebra of antidiagonal forms in `ClassicalAdjointForm`; for the
  general linear dual groups it is the analogous induction without a form.
