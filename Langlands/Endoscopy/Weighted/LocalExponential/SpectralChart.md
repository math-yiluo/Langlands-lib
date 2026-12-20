# Spectral criteria for the matrix exponential

Extend matrix entries to an algebraically closed normed extension and conjugate to upper triangular form. The triangularization argument adapts the eigenvector induction in `Langlands.Galois.QuadraticFrobeniusPatching.Polynomial`. Choose a first eigenvector and use induction on the remaining block. The diagonal entries are characteristic roots. When all have norm below $R$, a further diagonal conjugation by a geometric progression makes every entry strictly above the diagonal small as well.

The resulting conjugated scalar extension defines an injective algebra map. Its range is finite dimensional over the complete ground field and hence complete, even when the extension field is incomplete. Applying `MatrixChart` with this range gives the exponential series and scaled power limit in `forward_spectral`. Applied to $y-1$ the same construction in `inverse_spectral` produces an exponent with those properties whose powers tend to zero.
