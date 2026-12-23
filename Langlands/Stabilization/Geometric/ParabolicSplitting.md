# Single-place expressions for the parabolic forms

In James Arthur, *A stable trace formula III. Proof of the main theorems*, §2, pp. 18 and 22–23, (2.6) and (2.7) rewrite the parabolic forms in terms of a single distinguished place. For each argument $x$ in the appropriate distribution basis, `PlaceFactors` stores the weighted value $D_v(x)$ and ordinary factor $b_v(x)$ at each $v\in V$. Its `contribution` for coefficients $c$ and a set $s\subseteq V$ is
$$
 \sum_{v\in s}\sum_x c(x)D_v(x)\prod_{w\in V\setminus\{v\}}b_w(x).
$$
In particular, restricting $s$ leaves the complementary product over the original $V$. `contribution_restrict` proves the restriction when each omitted term vanishes. `Finite` requires finite support in $x$ separately for each $v$. This is used by `sum_contribution` to commute the finite sum and `finsum`.

`DifferenceInput` specifies two tables with the binary identities, the proper-group comparison, the values at $V$ and the singleton factors. `StableInput` selects the principal or auxiliary law according to a predicate on the global datum. In the principal case the input includes the two extreme centre quotient orders and proper-group vanishing on blocks containing the unstable place. For the auxiliary law the factor at a place still belongs to the given global datum. There is no requirement that the localization be elliptic. The `expand` lemmas invoke the finite induction of `PlaceSplitting`.

`ParabolicTerms.sub_par_split` first applies the coefficient comparison and subtraction for the forms on the test space, then expands the weighted difference and exchanges the sums. `ParabolicTerms.stablePar_split` does the expansion and exchange separately for each auxiliary group. Its outer sums preserve both the Weyl ratios and $\iota(M,M')$. Both results use the original linear forms of `ParabolicTerms` at the given test for the full-set values.

The binary hypotheses reflect Arthur, *On the transfer of distributions. Weighted orbital integrals*, (4.6), (6.1)–(6.3′), pp. 43 and 55–56, for regular arguments. The results here are conditional on those hypotheses for the entire specified bases, the finite support and the relevant lower comparisons. They do not supply singular splitting identities, prove the lower comparisons or certify that a particular choice of block values comes from a pure tensor.
