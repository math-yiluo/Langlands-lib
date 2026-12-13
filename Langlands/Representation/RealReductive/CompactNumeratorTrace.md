# Weight traces of Casimir terms

`weightTrace` records the diagonal entries of an endomorphism in a labelled basis, using the corresponding formal monomial for each entry. In the double matrix sum for a product, exchanging the indices moves a weight-raising operator around the trace at the cost of the inverse monomial. This is the finite formal version of trace cyclicity used in the compact character calculation.

The remaining identities adapt the dual-basis calculation of `HighestWeightCasimir` to a weight vector without assuming it is highest. The dual vector has opposite weight, so any nonzero coordinate of the dual exhibits an opposite index. The bracket of a basis vector and its dual belongs to the Cartan. Invariance of the form evaluates its action as the root evaluated at the vector representing the module weight. For the zero-weight terms, the coefficients in the duality calculation reconstruct that representing vector and give the Cartan part of the Casimir.

`pair_root_terms` counts positive and negative terms separately using uniqueness of the nonzero labels. If the term for a root satisfies the formal trace difference equation, multiplication of the opposite equation by the negative inverse monomial gives a common left factor. Adding then gives the equation required by `lap_mul_charSum`.
