# The classical matrix model of the adjoint representation

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel`
proves the parts of the classical matrix model in
`ClassicalAdjointParameterStatement` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`) that do not
depend on root vectors or on triangularization: the ambient adjoint
realization, the diagram action, the diagonal of a triangular element of the
dual group as a torus value, and the determinant clauses for the blocks of the
parameter. It builds on the continuous adjoint representation `adjointLift` of
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAlgebra`.
The mathematical setting is Appendix A.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin
(arXiv:2410.13504v3, pp. 151–156), where the parameter at `w` is conjugated into
the dual Borel subgroup by an element of the dual Levi subgroup; the module
works with an upper triangular conjugate `U = h⁻¹ φ(w) h` rather than a diagonal
one, since `φ(w)` need not be semisimple.
All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint`. Throughout, the
classes of a coordinate `a` of the standard representation are given by its
restricted weight `restrict L (weight k n a)`.

## Block matrices

* `blocks_iff_commute`: a matrix is block diagonal for a class function `ξ`
  (`Blocks ξ false`) exactly when it commutes with all diagonal matrices that
  are constant on classes. Consequently `blocks_mul` and `blocks_inv` show that
  block matrices are closed under products and inverses.
* `classSub ξ γ M` is the submatrix of `M` on the coordinates of class `γ`.
  `classSub_mul`: for a block matrix `M`, `classSub ξ γ (M * N)` is the
  product of the class submatrices; `classSub_one` is the identity case.

## The Gram matrix and the diagram automorphisms

* `weight_of_lt`, `weight_of_rev_lt`, `weight_of_not_lt` compute the weight of a
  coordinate (an axis, minus an axis, or zero at the middle of `SO (2n+1)`);
  `weight_rev` shows that reversal negates weights outside the linear case.
* `gramSign`, `gram_apply`, `gram_mul_gram`: the Gram matrix `gram k n` is
  antidiagonal with signs, and its square is `-1` for `Sp 2n` and `1`
  otherwise. `conjTranspose_mem`: the dual Lie algebra `lie k n` is closed
  under conjugate transpose.
* `restrict_axis_last`, `restrict_weight_middle`: for the nonsplit even
  orthogonal form the last axis restricts to zero, so the exchange `middle k n`
  of the two middle coordinates preserves restricted weights.
  `restrict_weight_rev`: for the unitary form, reversal negates restricted
  weights.
* `middleUnit` and `gramUnit` are the permutation matrix of the middle exchange
  and the alternating antidiagonal matrix as invertible matrices;
  `submatrix_middle` writes the middle exchange as conjugation by `middleUnit`,
  and `blocks_middle`, `blocks_mul_gram` record their block shapes (the latter
  for classes swapped with their negatives, `Blocks ξ true`).

## The adjoint realization and the diagram action

* `adjoint_eq_act`: each element acts on matrices through the parameter as
  conjugation by a block matrix (`act U false`), composed with negative
  transpose in the unitary case (`act U true`).
* `adjointPair` is the zero-monodromy pair of `adjointLift`, and `adjointRead`
  sends its elements to their matrices. `adjointPair_adjoint` shows that this is
  a `MatrixWeight.Adjoint` realization for the restricted weights: injective,
  closed under conjugate transpose, with each group element acting by `act`, and
  with zero monodromy.
* `lieTwist` is the diagram automorphism `twistLie t` on `lie k n`, and
  `diagramRep` lets `g` act by it exactly when `η g ≠ 1` (this needs
  `η ^ 2 = 1`). `supported_twistLie` shows that the diagram automorphism
  preserves the restricted weight supports, so `adjointDiagram` is a
  `ClassicalMatrix.Diagram`; `adjointDiagram_apply` is the formula
  `R (ρ g x) = if η g = 1 then R x else twistLie t (R x)` of the statement.

## The diagonal as a torus value

* `low i` is the coordinate of weight `axis i`.
* `diag_mul_diag_rev`: for an upper triangular element `U` of the dual group
  outside the linear case, `U a a * U a.rev a.rev = 1`, from the isometry
  equation read at the entry `(a, a.rev)`. `diag_mid`: the middle diagonal entry
  for `SO (2n+1)` is `1`, from determinant one.
* `torusOf d` is the cocharacter pairing `x ↦ ∑ i, x i • d i` with a family of
  units, and `diagUnit htri` is the family of diagonal entries `U (low i) (low i)`.
  `diagonal_torus`: every diagonal entry `U a a` is
  `torusOf (diagUnit htri) (weight k n a)`.

## Block determinants

* `weight_apply`, `sum_weight_apply`: the coordinates of a sum of weights of a
  set `S` of coordinates.
* `restrict_axis_eq_iff`, `restrict_neg_axis_eq_iff`: equality of restricted
  axes (or of a negated axis) is equality of the central coordinates
  `CentralBlocks.coord`. `coord_ne_neg_of_linear`: for a split linear Levi no
  axis restricts to the negative of another, by evaluating at the all-ones
  vector of the split centre.
* `sum_weight_block`: outside the unitary case, the sum of the weights of the
  coordinates of the class of `axis i` is the signed central block
  `CentralBlocks.block L i`. `sum_weight_block_linear`: for linear Levis,
  `block L i` is the difference of the weight sums over the class of `axis i`
  and the class of `-axis i`.
* `det_classSub_conj`: conjugating by a block matrix does not change the
  determinant of a class submatrix; `det_classSub_triangular`: for an upper
  triangular matrix it is the product of the diagonal entries of the class;
  `prod_diag_class` identifies that product with the torus on the sum of the
  weights of the class.
* `middle_eq_self`, `classSub_twistGroup`: outside the unitary case the diagram
  automorphism of the dual group does not change the class submatrix of a
  nonzero class. `twistGroup_unitary_apply` computes the unitary diagram
  automorphism entrywise, and `det_classSub_twist_unitary` shows that its class
  submatrix of class `γ` has the determinant of the class submatrix of `g⁻¹` of
  class `-γ`: up to diagonal signs that cancel, it is that submatrix transposed
  and reindexed by reversal. `det_classSub_inv`: the class determinants of `g`
  and `g⁻¹` are inverse.
* `matrixRep`, `matrixLift`: a continuous multiplicative family of matrices
  gives a continuous representation on column vectors; `matrixLift_det` computes
  its determinant character as the matrix determinant.
* `blockMatrix_mul` (outside the unitary case, for classes with
  `coord L i ≠ 0`) and `blockMatrix_mul_of` (where `η` is trivial) show that the
  blocks `φ.blockMatrix i` are multiplicative, and `det_blockClass` computes the
  class determinant of `φ(w)` through `U = h⁻¹ φ(w) h` for a block element `h`
  of the dual group.
* `block_clause` and `block_clause_unitary` are the two block clauses of
  `ClassicalAdjointParameterStatement` for the torus
  `τ = torusOf (diagUnit htri)`: outside the unitary case the block of the
  class of `axis i` is a continuous representation with determinant
  `τ (block L i)` at `w`; in the unitary case with `η w ≠ 1`, the block
  restricted along `j : H → G` with `η ∘ j` trivial has determinant
  `τ (block L i)` at any `u` with `j u = w * w`, since
  `φ(w * w) = φ(w) · twistGroup unitary (φ(w))`.
