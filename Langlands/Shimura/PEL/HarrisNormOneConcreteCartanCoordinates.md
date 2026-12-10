# Diagonal coordinates on the Harris elliptic and split Cartans

The explicit signature-unitary generators transport to the real norm-one Lie
algebra through `harrisNormOneReindexedLieInclusion`. The elliptic generators
exponentiate to imaginary phases in the signature basis. For the split
generators use the Witt basis at the distinguished place and the signature
basis at every other place. The boost weights are \(1\) and \(-1\) in the two
distinguished Witt coordinates and zero in the remaining coordinates. The
phase angles of the two distinguished Witt coordinates coincide.

`HarrisNormOneConcreteSplitCartanStatement` describes a split Cartan with any
fixed translate diagonal in these bases. The boost adds to coordinate zero
when the coordinate indexing sends zero to the first coordinate at the
distinguished place. At split coordinate zero, the diagonal entries are
the entries of the translate multiplied by the exponentials of the phase
angles. The proof uses the boost and elliptic factorization of
`harrisSplitCartan`, the one-parameter boost law, and the fact that Witt
conjugation fixes a phase diagonal whose first and last entries coincide.
`harrisNormOneSplitPoint_diagonal` then multiplies the zero slice by the
exponentials of the boost weights at an arbitrary real split parameter.
