# Positive auxiliary tests and the restricted comparison

`SquareComparisonStatement` gives a sufficient criterion for unitarity on the table used in `LateComparison`. It uses the component sum in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). Both arguments isolate auxiliary traces, with a positive sign at the prescribed factors. The criterion here is a deduction under a separate positivity condition on the selecting tests. The source arguments do not assert this condition for an arbitrary isolating test.

Fix a `Fibre` at the distinguished place. `ProductIdentity` uses a spectral term $M(f,t)$ on a distinguished identity test and an auxiliary test. The proper term is added to it. The other side is the sum over the global component group, weighted by the global orbit count divided by the group order. Each term has the global sign, the shifted distinguished distribution and the finite auxiliary character expansion. The function `R.main` of the slice plays no role. In particular there is no hypothesis that the spectral term expands in that same family of auxiliary traces.

`RestrictedProduct` requires the identity, vanishing of the proper term, the auxiliary coefficient prescription and matching of the shifted origin with the transfer from the packet table. `Selects ξ t` requires the auxiliary trace at the chosen label to be one and the others zero on the supports of the **endoscopic** expansions. `PositiveSelection` additionally requires that $M(\cdot,t)$ be nonnegative on the supported squares in `SquareForms`. This condition concerns the entire discrete contribution, including any spectral terms outside the endoscopic family.

Under the regularity and right invariance assumptions on the local Haar measure, the four conclusions are as follows.

1. At positive degree, one sufficient realization for each selecting test is `TraceSeries`, a convergent sum on each distinguished test with fixed nonnegative weights and local irreducible models embedded into representations with invariant positive forms. The index set can be infinite.
2. The restricted product identity with the other `RestrictedProduct` hypotheses identifies $M(\cdot,t)$ at a selecting test with the corresponding `fourier` distribution. The character is indexed by the inverse convention of `Late.Slice.Prescribed`.
3. With `ECR2` and `PositiveSelection`, each Fourier distribution is positive on the supported squares and their sum is the global orbit count times the normalized local packet trace.
4. At positive degree this last pair of conclusions gives unitarizability of every marked occurrence, with the component divisor already included in the packet trace.

The hypotheses leave the global realization, the actual selecting tests, and their positivity to be established in an application. There is no conclusion about integral multiplicities of individual Fourier distributions.
