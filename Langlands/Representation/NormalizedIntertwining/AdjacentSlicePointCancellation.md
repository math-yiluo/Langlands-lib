# Cancellation of an adjacent slice at a single point

For an adjacent transposition (i j), the normalized intertwining operator
depends on the parameters only through the difference s_i − s_j. Its
rational behaviour can therefore be studied on the one-dimensional slice
`AdjacentSliceFamily`, whose parameter is z at the index i and 0
elsewhere. This module shows how to remove a zero of the denominator of a
slice presentation at a prescribed point z₀.

## Quotients of the fixed numerator

`exists_quotientAdjacentSlice` takes a slice presentation P whose
denominator factors as d · b₀. It also takes a polynomial operator family
A on the fixed parameter space with P's fixed-space numerator equal to
d · A. From these it builds a slice presentation Q with denominator b₀
whose numerators satisfy P.num z = d(z) · Q.num z. The new numerators
transport A along the identifications of the induced spaces at varying
parameters with the space at parameter zero. They intertwine because P's
numerators do and d is not identically zero.

## Cancelling linear factors

`exists_regularAdjacentSlice_of_vanishing` starts from a presentation P₀
that is regular somewhere on the slice, a normalized slice presentation P,
and a point z₀. It assumes that every normalized slice presentation whose
denominator vanishes at z₀ also has vanishing numerator at z₀. Under this
hypothesis it produces a normalized slice presentation that is regular at
z₀.

The proof is an induction on the degree of the polynomial in the slice
character coordinate that represents the denominator. If the denominator
vanishes at z₀, it is divisible by the linear factor of the coordinate at
z₀. By hypothesis the numerator vanishes there as well. Hence each scalar
coefficient of the fixed-space numerator, obtained by applying a linear
functional to its value on a fixed vector, is a regular function vanishing
at z₀ and is divisible by the same linear factor. The Library lemma
`exists_polynomial_operator_quotient_of_linear_tests` turns these scalar
divisions into a division of the operator family. Then
`exists_quotientAdjacentSlice` gives a slice presentation with a
denominator of smaller degree, which is again normalized by
`isAdjacentSliceNormalization_of_cancel`.
