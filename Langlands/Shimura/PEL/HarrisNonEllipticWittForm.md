# The real Witt Levi and regular adjoint displacement

The stabilizer of the distinguished isotropic line acts on the Witt flag at
the distinguished real place. The weights on the two isotropic coordinates
and their complement are \(1,-1,0\). The definition
`harrisRealWittLeviSubgroup` takes the fixed subgroup of
`harrisRealLeviRetraction`, whose matrix action projects to the weight blocks at
the distinguished place and is the identity at every other place.

The theorem `exists_harrisRealWittLevi_of_preserves_weights` starts with a real
point whose distinguished Witt matrix has zero entries between distinct weight
spaces. Its first Witt column is a multiple of the first basis vector.
Invertibility forces the multiple to be nonzero, so the point stabilizes the
isotropic line. Its matrix is already fixed by the block projection, which
puts the point in the Levi. The theorem
`exists_harrisRealWittLevi_of_commute` obtains the same block condition from
commutation with a diagonal Witt matrix whose values distinguish the different
weights. At an entry \(i,j\), commutation makes the product of that entry with
the difference of the two diagonal values zero.

The theorem `isRegularSemisimple_normalized` uses
`pointMatrices_normalized` to express normalization as multiplication by a
nonzero real scalar at every place. In a complex eigenbasis the same scalar
multiplies all the eigenvalues, preserving their distinctness.

The theorem
`injective_harrisRealUnipotentAd_displacement_of_isRegularSemisimple`
shows that \(X\mapsto X-\operatorname{Ad}(p^{-1})X\) is injective on the
positive Witt Lie algebra for a regular semisimple \(p\) in the line
stabilizer. A vector in the kernel commutes with \(p\) and has cube zero by
the positive Witt multiplication rule. In the complex eigenbasis of \(p\)
at each real place, distinct eigenvalues force the commuting matrix to be
diagonal. Its diagonal entries have cube zero and hence vanish. The real
matrix chart is injective, so the original vector is zero.

These are consequences of the Witt block projection in
`HarrisRealLeviProjection`, the adjoint formula in `HarrisRealUnipotentBCH`,
and the complex matrix eigenframe lemmas in `SignatureEllipticEigenbasis`.
