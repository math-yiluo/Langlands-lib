# The positive compact block of the Harris pair

`harrisProjectiveIndex` distinguishes the negative line from the
positive coordinates of the signature matrix at the noncompact
place. `harrisPositiveBlock` forms a block diagonal matrix with an
arbitrary positive block and a scalar on the negative line.

`harrisPositiveCompact` embeds the unitary group on the positive
block into the Harris stabilizer. The negative block and matrices at
the other places are identity matrices and the multiplier is one.
The map is continuous. Entrywise differentiation gives
`harrisPositiveCompactLie`, which extends a positive-block matrix
by zeros.

In the Harris Iwasawa sum, the complexified stabilizer commutes with
the distinguished signature matrix. Its distinguished matrix is
therefore block diagonal. Subtracting the scalar matrix given by
its negative entry leaves a positive-block matrix. The scalar and
the other places belong to the split centralizer. Together with
the split element and the positive Lie subalgebra this proves
`exists_harrisWitt_levi_add_positive_add_compactBlock`.
