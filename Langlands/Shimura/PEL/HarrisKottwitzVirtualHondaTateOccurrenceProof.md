# The prescribed root in the twisted power

`virtualFiniteOccurrence` proves `VirtualFiniteOccurrenceStatement`.
`virtualRootTwist` supplies a Weil number $\alpha$ for the original field
size and a left eigenvector for an invertible prime-local matrix with
eigenvalue $\beta$, where $z=\alpha\beta$. Apply the assumed
`HondaTateExistenceStatement` to $\alpha$. The comparison
`end0ToAbelianScheme` is injective and preserves Frobenius, so the rational
minimal polynomial of Frobenius in the abelian scheme category coincides
with that of $\alpha$.

`virtualMatrixTwist` gives the unit and the matrix coordinates on the
rational endomorphism algebra of the power. Transport a polynomial relation
through these coordinates by naturality of polynomial evaluation. Applying
`virtualTwistSpectrum` to the resulting block matrix shows that the
polynomial vanishes at $\alpha\beta$.
