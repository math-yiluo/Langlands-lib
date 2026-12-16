# Cyclic rotation of affine generic characters

Let $F$ be a nonarchimedean local field, $\varpi$ a uniformizer and
$m\ge 0$. The matrix $A$ defined by `kpAffineRotation` in rank $m+1$ has
ones on the superdiagonal, $\varpi$ in the lower left corner and zeros
elsewhere. The theorem `kpAffineRotation_properties` proves
`KPAffineRotationStatement`. Its determinant is $(-1)^m\varpi$.
Conjugation $g\mapsto AgA^{-1}$ sends the pro-unipotent Iwahori radical
$I^+$ into itself and preserves the affine test there for every additive
character of the residue field and every constant tuple of weights.
`isKPCharacterTest_affineGenericTest` also verifies the compact subgroup
character test conditions for arbitrary weights.

## Proof

Factor $A$ into a diagonal and a cyclic permutation to compute its
determinant. On the entries of $g-1$, conjugation increments both indices
cyclically and multiplies by $d_i/d_j$, where only the last diagonal
factor $d_m=\varpi$ may differ from one. When exactly one index wraps,
this factor converts the weak and strict valuation bounds into one
another. Applying the calculation also to the inverse gives membership
in $I^+$. In the affine coordinates the factor $d_i^{-1}$ at the start
of each edge cancels $d_i$, leaving the weight $d_j^{-1}$ for the next
edge. The sum with constant coefficients is unchanged. The character
test conditions follow from left covariance of the affine test and its
values at the identity and outside the subgroup.

This is an internal calculation with the affine coordinates. It provides
a symmetry with determinant of valuation one for studying traces of
compact subgroup characters on covering groups.
