# Kottwitz's archimedean factor for the Harris signatures

The theorem `harrisArchimedeanFactor` proves `HarrisArchimedeanFactorStatement`.
For an exhaustive list of pairwise inequivalent packet members of length $m$,
Kottwitz's factor is $m\,|\pi_0(G(\mathbb R)/Z(\mathbb R))|$.
The two factors can be evaluated separately.

The proof uses `harrisIrreducibleCoefficientFinite` to deduce that the coefficient
space $W$ is finite-dimensional over $L$ from the assumed irreducibility of the
complex coefficient. This supplies the instance required by the packet count.

Under the hypothesis that $n \ge 3$ or that there is a second real place,
`harrisKottwitzComponentCount` gives `componentCount D.rationalInvolution = 1`.
Rewriting and multiplying by one reduces the goal to $m=n$.
The proof applies `harrisDiscreteSeriesPacketCount` with the same rank hypothesis,
irreducibility, central character, Haar measure and packet. The separation,
membership and exhaustiveness hypotheses give precisely the enumeration required
by that theorem.
