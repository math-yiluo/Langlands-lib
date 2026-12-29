# The Levi projection of the standard parabolic subgroup schemes of `Sp_{2n}` and `SO_{2n+1}`

For a characteristic-zero field `K`, the module `Langlands.Global.ClassicalMatrixModel` defines the split group
`splitBC K b n` (`Sp_{2n}` for `b = .sp`, `SO_{2n+1}` for `b = .oddSO`) as the isometry group
scheme of the antidiagonal Gram matrix `SplitBC.gram b n K` (with the determinant-one
condition in the odd orthogonal case), and its standard parabolic,
Levi and unipotent subgroup schemes `standardParabolic K b n c`, `standardLevi K b n c` and
`standardUnipotent K b n c` for the cuts `c : EvenOrthogonal.Cuts n`, as the block subgroup
schemes of the weights `cutWeight b n c = -SplitBC.cutLabel b c`. This module applies the
general Levi projection of `Langlands.GroupScheme.FormIsometryLeviProjection` to them.

The retraction and block formula work over every field for these bilinear equations
and block intersections. The identification with split odd special orthogonal
groups applies when `2` is invertible. In particular the characteristic-zero
setting of Arthur §1.2, p. 6 includes completions above 2.

In Arthur's proof of Proposition 2.3.1 (J. Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups*, §2.3) the global intertwining operators
`M_{P'|P}` are attached to standard parabolic subgroups `P = M N` of the global group; the
Levi projection `P → M` is the map through which a representation of `M` is inflated to `P`.

## Contents

- `isFormWeight_cutWeight K b n c`: the weights `cutWeight b n c` are compatible with the Gram
  matrix in the sense of `FormIsometry.IsFormWeight`. The only nonzero entries of the Gram
  matrix are at the pairs `(i, i.rev)`, and the label of `i.rev` is the negative of the label
  of `i` (`SplitBC.cutLabel_isSelfDual`), so the two weights add up to zero. Reindexing the
  sum of the labels by `Fin.rev` then shows that the sum equals its own negative, so the
  weights sum to zero, which is what the determinant cut of `SO_{2n+1}` requires.
- `standardLeviProjection K b n c : standardParabolic K b n c ⟶ standardLevi K b n c` is
  `FormIsometry.leviProjection` for these weights: the limit at zero of conjugation by the
  diagonal cocharacter with exponents `cutWeight b n c`. On points it is the block diagonal
  part of a matrix (`FormIsometry.pointsEquiv_leviProjection`).
- `standardLeviHom_comp_standardLeviProjection K b n c`: the Levi projection restricts to the
  identity on the standard Levi subgroup scheme.

## Provenance

The module is internal: it checks the compatibility of the weights with the Gram matrix and
applies the general construction. No literature theorem is invoked.
