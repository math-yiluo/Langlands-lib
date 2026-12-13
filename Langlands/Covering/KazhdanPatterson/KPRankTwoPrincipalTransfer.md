# Transfer of rank-two principal series

For the zero determinant twist and an arithmetic Hilbert symbol or its inverse,
`KPPrincipalSeriesCharacter.rankTwoTransfer` takes the normalized ordinary
induction of the two characters `rankTwoParameter`. Its arguments include
the diagonal pairing formula for the cocycle after twisting by zero.

`rankTwo_principal_star` assumes `KPCoverInducedCharacterFormulaStatement`.
Under this hypothesis it computes the star values of the genuine principal
series even when the induction is reducible. If $x^n$ is regular and split,
then $x$ is diagonal in the same basis. For each of the two eigenvalue
orderings, equivariance of the star map under conjugation and its diagonal
formula identify the conjugated lift with the corresponding central torus power
section. The character of the inducing representation there is its trace.
`rankTwo_torus_trace` supplies the product of the two parameter values times
the power index. Multiplication by the Weyl factor cancels the two relative
discriminant weights, yielding the prescribed sum. A nonsplit regular power
has no singleton Levi classes, so the character value is zero. Uniqueness of
local character values makes the answer independent of the diagonalizer.

Both parameters are trivial on the $n$th roots of unity and have open kernels.
Applying `isKPCharacterLift_rankTwoLinearPrincipal_iff` now gives
`isKPCharacterLift_rankTwoTransfer` under the same character formula and the
additional hypotheses of irreducibility on both sides. This derives the
principal-series case directly from induction and the explicit star transform.
