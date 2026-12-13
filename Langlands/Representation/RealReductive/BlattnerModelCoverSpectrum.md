# Descent of the Blattner spectrum

This gives the compact multiplicity comparison for the covering argument in
Knapp (1986), Theorem 9.20, printed pp. 310–311. The normalization is that of
`BlattnerModel`, following Wallach, *Real Reductive Groups I* (1988), §6.7.6,
printed pp. 200–201.

For a compact Cartan cover of connected groups let `F` pull a form back to the
covering Cartan. `spectrum_descend` assumes the spectrum for a module upstairs
at the pullback of a regular Harish-Chandra parameter downstairs. Its conclusion
concerns the Lie action transported by the inverse complexified differential.

* `highestWeightSpace_eq` identifies the highest spaces at `ν` and `F ν` inside
  the same vector space. The Cartan equations agree by surjectivity on Cartans,
  and the annihilation equations agree by the image formula for root spaces.
  This also transfers finite dimensionality.
* `integral_of_highestWeightSpace_ne_bot` addresses the change of character
  lattice. For a nonzero highest space upstairs, `blattnerBottomWeight` writes
  the weight as the lifted bottom weight plus a list sum of positive roots.
  The bottom weight is integral downstairs by compact Cartan dominance and
  integrality. Applying the inverse of `F` and adding the integral roots proves
  integrality downstairs. Dominance follows from the positive factors relating
  root pairings. Together these imply the required vanishing.
* A dominant integral weight downstairs pulls back to one upstairs. Transport
  the action and sign by the compact Weyl isomorphism, verifying their values
  on lifted normalizer representatives by adjoint equivariance and determinant
  invariance. Reindex the sum by the inverse isomorphism. The two half sums
  pull back under `F`, and `partitionEquiv` maps each multiset of noncompact
  positive roots to the multiset of lifted parts, preserving the required sum
  under `F`. Thus the corresponding partition counts agree term by term.
