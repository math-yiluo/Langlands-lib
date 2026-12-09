# Levi conjugation on the inversion coordinates

`inversionLeviAction` groups the scalar coordinates of the standard
intertwining integral into rectangular blocks. On the block indexed by
the inverted pair \(i,j\), the action of the target Levi element \(m\)
is \(X_{ij}\mapsto m_i X_{ij}m_j^{-1}\). Multiplication by the inverse
Levi element gives the inverse on coordinates.

The formula `radicalCoordinates_leviAction_symm` identifies this action
with conjugation of matrices. Extension by zero from the inversion
pattern to the full upper radical commutes with the action because each
rectangular block transforms independently.

Grouping the coordinates preserves the product measure by
`measurePreserving_radicalPatternCurry`. When all Levi factors have
normalized determinant one, rectangular Haar scaling gives preservation
on each block. Taking the product and undoing the grouping proves
`measurePreserving_inversionLeviAction`.
