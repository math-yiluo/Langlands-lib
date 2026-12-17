# Reverse segment embedding from the segment diagram

The theorem `discreteSeriesSegmentReverseEmbedding` proves the
dual form of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989),
Lemma I.8 (ii), for the real and complex parameter systems. It applies
`discreteSeriesSegmentReverseEmbedding_of_diagram` to
`discreteSeriesSegmentDiagram`. The resulting injection takes the induction
of the given segment quotients into the induction of the discrete series
blocks in the reverse of the specified decreasing order.

`exists_reflectedSegmentQuotient` twists each given segment quotient by
a determinant character with exponent $-2x_i-k_i$, shifting the segment
$[x_i,x_i+k_i]$ to $[-x_i-k_i,-x_i]$. This negates its centre
$\mu_i=x_i+k_i/2$, so $\mu_i-\mu_j<1$ for $i<j$ gives the lower bound
$-1<(-\mu_i)-(-\mu_j)$ required by the diagram.
The theorem `segmentQuotientHermitianDual` gives the invariant Hermitian
pairing of the given and reflected quotients. The proof applies
`reverseEmbedding_of_inputs` with these constructions and
`inducedHermitianTranspose`. The transposition takes
the diagram surjection for the reflected parameters to the required
injection for the original parameters. The reversal within each segment
identifies its reflected exponents with the negatives of the original
ones. Reversing the specified decreasing order then puts those negatives
in decreasing order, as required before transposition.
