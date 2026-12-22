# Actual special linear points and the matrix topology

The module `Langlands.GroupScheme.SpecialLinearPointTopology` compares two
topologies on the points of the special linear group scheme
`SpecialLinear.groupScheme n R` over an affine test algebra `S`:

- the topology `affinePointsTopologicalSpace` of `AffinePointTopology`, induced by
  evaluating regular functions at the point, and
- the subspace topology of `Matrix.SpecialLinearGroup n S` inside the matrices over
  `S`, which Mathlib provides in `Mathlib.Topology.Algebra.Group.Matrix`.

It is the special linear analogue of `Langlands.GroupScheme.GeneralLinearPointTopology`
and follows the same proof.

## Results

- `affinePointsEquiv_entry_evaluation`: the `(i, j)` entry of the matrix
  `affinePointsEquiv n R S x` is the evaluation of the global entry function
  `entrySection n R i j` at `x`. The proof compares the affine point comparison with
  the scheme point comparison through `Corepresented.pointsEquiv_eq_affinePointsEquiv`
  and reads off entries with `pointsEquiv_apply_apply`.
- `continuous_affinePointsEquiv`: the comparison is continuous, because each entry is
  the evaluation of a fixed regular function.
- `continuous_classify`: for a topological ring `S`, every element of the coordinate
  ring is a continuous function of the determinant-one matrix it is evaluated at.
  The element is a polynomial in the entries; the proof is induction on that
  polynomial.
- `affinePointEvaluation_map_classify`: evaluating the spectrum point of the
  classifying map of a matrix applies the classifying map to the coordinate.
- `continuous_affinePointsEquiv_symm`: the inverse comparison is continuous, by
  `continuous_affinePoints_iff` and the two previous results.
- `affinePointsHomeomorph`: the comparison as an isomorphism of topological groups
  `(groupScheme n R).affinePoints S ≃ₜ* Matrix.SpecialLinearGroup n S`, with its
  `apply` and `symm_apply` simplification lemmas.
