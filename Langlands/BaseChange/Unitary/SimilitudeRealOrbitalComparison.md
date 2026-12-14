# The real orbital comparison for similitude groups

Assume `SimilitudeDiagonalHaarComparison` and the class function pairing `SimilitudeArchimedeanMatch`. Let $x$ and $y$ be lower and upper real points and let $c$ conjugate the diagonal image of $x$ to the ordered norm of $y$. Suppose conjugation by $c$ on the diagonal image also identifies the lower centralizer with the upper twisted centralizer and carries its measure to the specified upper measure.

For compatible quotient measures, the twisted orbital integral at $y$ of the centrally averaged upper test equals the ordinary orbital integral at $x$ of the centrally averaged lower test divided by $l$. Both averages use `similitudeDiagonalHaar`.

This is the equality of real factors in `SimilitudePrescribedOrbitalFactorization`, isolated for arbitrary real points with the stated transport. The class function pairing yields the comparison at the ordered product in cyclic coordinates. Projection to the initial coordinate transfers the conjugation and measure hypotheses. Raising the positive diagonal to the power $l$ gives the factor $1/l$ by the Haar comparison. The statement assumes the centralizer identification and does not assert its existence.
