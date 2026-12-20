# Multiplicities with a fixed packet character

For a paired packet, `jointFiber χ σ` collects all occurrences carrying
character $χ$ and label $σ$. The following finite Fourier calculation is
useful for tracking the retained blocks in the sign reductions of AGIKMS
§§5.2–5.3, including cases with repeated characters.

Let $L$ and $P$ be packets, $q$ a homomorphism from the first finite
component group to the second component group, and $I$ a map from labels
of $L$ to finite complex linear combinations of labels of $P$. Suppose the
weighted sums agree as in `PairedPacket.Branching`. Then `sum_eq_card` gives

$$\sum_{i:\,\chi_i=\chi} \operatorname{Re} I(L_i)_\sigma
= \#\{j:\chi_j\circ q=\chi,\ P_j=\sigma\}.$$

The proof applies `WeightedIdentity.coefficients`, evaluates the coefficient
at $σ$, and takes real parts. The right hand side is a sum of indicators.
In `exists_source`, the occurrence $j$ makes this count positive, so some
matching term on the left has positive real part. Conversely, when all
terms at $σ$ have nonnegative real part, a positive term on the left yields
a matching occurrence on the right (`exists_target`). Neither assertion
requires injectivity of the label or character maps.
