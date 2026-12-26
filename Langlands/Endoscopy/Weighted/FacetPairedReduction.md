# Full fixer reductions for a pair of Levi slices

The decomposition of an inner face in Waldspurger, *Endoscopie et changement
de caractéristique – intégrales orbitales pondérées* (2009), §5.3, Lemme 5.1,
uses two compact subgroups in the intermediate Levi at the same position.
For the comparison of their actions it suffices to have full reductions onto
one residual group. This module derives that input for `FacetFaceCellsOuterProof`
from a tame comparison and two image comparisons. The construction is internal
to the formulation using `Compact`, `Residual` and `Chart.Coordinates.Reduction`.

## From full compacts to reductions

For a compact reduction `U` with `h : U.Full`, the subgroup `U.K` equals
the full fixer by extensionality. The definition `Compact.Full.reduction`
transports the homomorphism onto the residual group, its surjectivity and
the openness of its kernel along this equality. For lattice vectors `X` and
`Y` with `Y.val = g.val • X.val`, subtype extensionality identifies `Y`
with the lattice vector given by stability. Equivariance of the compact
reduction then gives the required equivariance of leading terms.
`CommonModelStatement.reductions` applies this construction on both sides
of a common model.

## Matching in both directions

`commonReduction_of_tameModel_nonTameImage` uses `commonReduction_of_pieces`
from `FacetModelImage`. For either order of the charts, consider a fixed
position and an element of the first fixer.

* If all root values have denominator prime to the residue characteristic,
  `TameCommonModelStatement` supplies two full compacts. From their reductions,
  `Chart.Coordinates.exists_matches_of_reductions` lifts the image of the
  given element to the other fixer. Equality of the images gives matching
  on every grade. For the reverse comparison the two reductions of the same
  type of model are used in reverse order.
* Otherwise some root value has denominator divisible by the residue
  characteristic. In this case the hypothesis `NonTameImageStatement` in
  the chosen order gives the matching element directly.

The two inclusions identify the images of the fixers acting on all grades.
`fixedGrade` and `liftGradeStatement` give the exact grade ranges.
`fullFixerTopology` gives compactness and `kernelOpen` gives openness of
both kernels. Thus the common image is finite and gives the residual group
and the two full reductions in `CommonReductionStatement`.

## Return to the slices

`Inherited.Parabolic.Slice.exists_paired_at_of_reductions` restricts the
position to the Levi transport and applies `CommonReductionStatement` there.
For each chart it obtains openness and compactness of the fixer from
`fullFixerTopology`. At **every** depth the range of the leading map is
the grade by `fixedGrade` and `liftGradeStatement`. The range equality
stored in a slice itself concerns only its specified depth. The all-depth
equalities allow `Reduction.toCompact` and `Reduction.toCompact_full` to
form the two inherited `At` data over one residual group. This step uses
neither a reductive grading nor a nilpotent support comparison.
