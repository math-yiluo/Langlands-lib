# Principal calculations and ordinary tensors on two packet orbits

`StarPrincipalRowStatement` is a reduction of the ordinary and twisted transfer inputs to the Jacquet comparisons in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, pp. 170–174](https://arxiv.org/abs/2410.13504v3). It assumes `StarPrincipalTestsStatement` and `MixedStableFixedStatement`.

Each `Case` specifies two bounded tempered keys of the same family, a selected label and length, and the existence of a twisted calculation on principal matching tests for the indicated Jacquet operator. The selected copies are all occurrences of that label and length.

For each ordinary split, a test on the ambient table is assigned an `Expansion`, a finite sum of tensors of connected tests. The two tests in each term carry their group indices. Its product evaluation uses `MixedStable.ordinary` on each factor, with the negative factor first. The coefficients are complex and may include normalizing constants.

`FiniteDescent` asks for a common finite linear combination of descended tests giving the ordinary Jacquet identity on a finite set of irreducibles and the two-factor identity on a finite rectangle. The two sides of the rectangle consist of individual iterates of either endpoint packet for the corresponding factor. At the actual starting and finishing packets the tensor sums must satisfy `StarDistributionTable.Matched`, and at the start they must satisfy `Concentration`.

`Row` requires a common collection of cases for the outer splits and for recursion at one negative copy. The keys must coincide with the ordered endoscopic choices at both ends, with the prescribed counts. The recursion also requires determinant agreement and cuspidal partners above order one.

Given the local component tempered input and the bounded even orthogonal packet actions, this row yields `StarDistributionTable.Row` for the same shortening and operators. The hypotheses retain the analytic matching, finite descent and twisted calculations.
