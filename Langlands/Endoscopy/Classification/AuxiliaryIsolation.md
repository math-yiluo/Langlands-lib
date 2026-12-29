# Isolating local coefficients in product character comparisons

Let $Z$ give provisional values on the full component quotient $H$, indexed after the Arthur shift. For each character $\chi$ of $H$, `AuxiliaryComparison` takes auxiliary packets with independent characters and a chosen multiplicity-one tuple as in `AuxiliaryFamily`. It takes finite spectral rows with natural weights and admissible divisor $d$ as in `SpectralRows`. It requires the following equality on all tests $f$ at the distinguished place and all auxiliary tuples of tests $t$.

$$
d\sum_{b\in H}\chi(-b) Z(b,f) P(b,t)
=|H|\sum_j w_j\,\theta_{\pi_j}(f)\,T_{a_j}(t).
$$

Here $P$ is the product of the auxiliary packet sums weighted by the pairings at $b$, and $T_{a_j}$ is the product of the characters with tuple of labels $a_j$. The row $j$ has distinguished label $\pi_j$ and weight $w_j$. The auxiliary data may vary with $\chi$.

`isolate` views both sides as functions of $t$ and applies the functional of `AuxiliaryFamily.selector`. It replaces $P(b,\cdot)$ by one and kills all rows except those with the selected tuple. `SpectralRows.evaluate` groups the surviving rows by distinguished label. `isolateProducts` uses positivity of $d$ and divisibility of these counts to construct `Provisional.Isolation`. Its packet and normalized distribution are thus available by `Isolation.packet` and `Isolation.distribution`.

The comparison models the selection argument of Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.14)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.8)–(8.4.10), with denominators cleared and the Fourier sum written out. It is formulated on full labels and the full component group as used by `PacketTable`. This construction does not lift an orbit identity to full labels, produce the global comparison, or assert unitarity or a transfer identity for the provisional values.
