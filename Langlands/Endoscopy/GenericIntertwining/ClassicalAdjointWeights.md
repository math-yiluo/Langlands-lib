# The archimedean parameter on the adjoint weight spaces

`ClassicalAdjoint.Parameter.toClassical` constructs an
`ArchimedeanClassical.Parameter w η L P` from a continuous cocycle `φ` in
the dual Levi of a standard classical Levi `L`. The form must fit `L`,
`η² = 1`, and the initial weights of the path must be positive for `L`.
The construction applies to the Weil part of an admissible L-parameter.
It uses only the cocycle properties in `ClassicalAdjointParameter`. The
presentation results additionally use boundedness up to a twist.

The construction combines the matrix model `ClassicalAdjoint.adjointModel`
with the weight restrictions of `ClassicalAdjointTransport` and the
argument of `classicalMatrixParameter` for the archimedean case. These
are the adjoint representations and pinned actions used in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix A.6, pp. 151–156.

## Representations and relative lifts

The representation `V β` is the ordinary representation of
`constituent hη ht φ β`, with continuity from `constituent_continuous` and
duality from `MatrixWeight.Adjoint.dual`. Its pinned counterpart is
`(adjointDiagram hη ht φ).pin β`. These identifications hold by definition
(`Parameter.toClassical_V` and `Parameter.toClassical_pinned`). Consequently
`moveConstituent` and `moveDiagram` apply to these representations under
relative transport, with the same linear equivalence `moveFibre`. The
representations depend on the cocycle and the weight independently of the
path and of the element `w`.

`Parameter.triangularizer` chooses an element of the dual Levi putting the
value of the cocycle at `w` into upper triangular form by ordinary conjugation.
The torus is `torusOf` the diagonal units of this triangular matrix. The root
basis and Levi part on returning weights come from `pinnedRootMatrices` and
`ClassicalMatrix.Model.levi` applied to the adjoint model for this choice.

## Block determinants and presentations

`Parameter.toClassical_block` identifies the torus on a signed GL block of
nonzero restricted coordinate with the determinant of the continuous block
representation at `w` for the split and nonsplit orthogonal diagram cases.
This covers `w = -1` over the complex numbers and `w = j` over the reals.
For a real unitary group `Parameter.toClassical_unitary_block` uses
`block_clause_unitary` with the embedding `RealWeil.ofComplex`. On this
subgroup the component character is trivial, while it is `-1` at `j`.
`RealWeil.j_sq` realizes the required square as the image of `-1`, so the
determinant is taken at `-1` in the complex Weil group. Each identification
includes the intertwining formula with the submatrix of the given cocycle.

For a twist of a bounded parameter by characters of the restricted
coordinate weights, `Parameter.complexPresentations` and
`Parameter.realPresentations` give presentations on every weight of
`toClassical`. Both apply `constituent_semisimple` and then the constructors
in `ArchimedeanClassicalPresentation`. In the complex case the form character
is trivial. In the real case its restriction to the complex Weil subgroup
is trivial, which is exactly where semisimplicity is needed.
