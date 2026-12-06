# Restricting Harris actions to the determinant-one product

The restriction `harrisDetOneProductRestrict` precomposes a bounded Harris
action with the inclusion of the determinant-one product. If the scalar
circles act by a character, the action pulled back to the product cover is
the restricted action multiplied by that character. Surjectivity then
identifies invariant subspaces in the two actions. An intertwiner between
actions with the same scalar character extends from the determinant-one
product to the Harris group. Joint continuity descends along the open
quotient and follows from joint continuity of the restricted action and
continuity of the character.

For a subgroup containing the circles, each orbit vector differs from a
determinant-one orbit vector by scalar multiplication. This gives equality
of orbit spans and hence equality of the submodules of finite vectors.

For a unitary character the scalar multiplier preserves inner products
and the norm of every matrix coefficient. Pull the coefficient back to
the product cover, replace its norm by the one from the determinant-one
factor, and integrate out the scalar circles with their probability
measure. This gives
`harrisDetOneProductRestrict_matrixCoefficient_memLp_iff` for the
pushed-forward measure and the prescribed measure on the determinant-one
product.

These are the product-cover versions of the comparisons for one signature
unitary group in `SignatureUnitaryCentralCoverRepresentations`.
