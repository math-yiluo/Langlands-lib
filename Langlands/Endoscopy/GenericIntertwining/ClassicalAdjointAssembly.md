# The adjoint parameter from a triangularization in the dual Levi subgroup

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAssembly`
derives `ClassicalAdjointParameterStatement` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`) from one
hypothesis, `Triangularizable L` for every standard Levi `L`. It combines:

* the continuous adjoint representation `adjointLift` and its identification
  `adjointLiftEquiv` with the dual Lie algebra, from
  `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAlgebra`;
* the semisimplicity theorem `adjointLift_semisimple`, from
  `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointSemisimple`;
* the ambient realization, diagram action, torus and block clauses, from
  `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel`;
* the fibre bases and pinned models, from
  `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointRoots`.

The mathematical setting is Appendix A.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin
(arXiv:2410.13504v3, pp. 151–156). There the parameter at `w` is conjugated
into the dual Borel subgroup by an element of the dual Levi subgroup ("we may
assume `m(u) ∈ T̂`", p. 155). The module conjugates it to an upper triangular
matrix instead of a diagonal one, because the value at `w` need not be
semisimple.
All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint`.

## Conjugated readings

* `conjRead R h` is the linear map `x ↦ h⁻¹ * R x * h`. `conjRead_apply`
  computes it, and `conjRead_injective` shows it is injective when `R` is.

## Triangularization

* `Triangularizable L` (a `Prop`) says: every element `U` of the dual group
  `group k n` that is block diagonal for the restricted weights
  `restrict L ∘ weight k n` is conjugate, by an element `h` of `group k n`
  that is also block diagonal for them, to an upper triangular matrix
  `h⁻¹ * U * h`. Mathematically, every element of a connected reductive group
  lies in a Borel subgroup. The block diagonal elements of `group k n` form the
  dual Levi subgroup, and its upper triangular elements form one of its Borel
  subgroups. This module assumes the property as a hypothesis and does not
  prove it.

## The model

`adjointModel hL ht hη φ P hP w hh hb htri` is a `ClassicalMatrix.Model` for the
adjoint pair `adjointPair hη ht φ`, its realization `adjointRead hη ht φ`, the
coordinate weights `weight k n` and the torus `torusOf (diagUnit htri)`. Here
`h` lies in `group k n`, is block diagonal (`hb`), and makes
`h⁻¹ * φ(w) * h` upper triangular (`htri`). Its fields are:

* `adjoint := adjointPair_adjoint` and `diagram := adjointDiagram`;
* `pinned`: `pinned_model` with the diagram identity `adjointDiagram_apply`,
  for each `β ∈ P.returning`. Such a `β` lies in `P.P₁ ⊆ positiveWeights L`;
* `read := conjRead (adjointRead hη ht φ) h` (`adjointModel_read`);
* `basis`: `fibreBasis`. By `fibreBasis_apply`, the conjugated reading of its
  element at `a` is the root vector `rootVec (leadOf a)`. By
  `weight_sub_of_rootVec` and `leadOf_spec`, each nonzero entry `(i, j)` of it
  has `weight i - weight j = a`;
* `U := h⁻¹ * φ(w) * h`, with `diagonal` from `diagonal_torus`;
* `conjugation`: follows from `adjointRead_rep` and `adjointDiagram_apply`.
  `φ(w) X φ(w)⁻¹` read through `h` is `U (h⁻¹ X h) U⁻¹`.

## The statement

`classicalAdjointParameter_of_triangularizable` proves
`ClassicalAdjointParameterStatement` from `Triangularizable L` for all standard
Levis `L`. For a parameter `φ` and `w`, the hypothesis applied to `φ(w)` gives
the element `h`. The representation is `adjointLift` with `adjointLiftEquiv`.
The semisimplicity clause is `adjointLift_semisimple`. The model is
`adjointModel`, with torus `torusOf (diagUnit htri)`. The two block clauses are
`block_clause` (outside the unitary case) and `block_clause_unitary`.
