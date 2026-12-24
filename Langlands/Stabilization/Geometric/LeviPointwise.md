# The fixed Levi block before summing over the basis

Arthur, *A stable trace formula III*, pp. 22–26 and 39–42, uses the single-place expansion of the weighted distributions and then the epsilon maps to identify the contribution of one global Levi orbit. This module works with the block for its representative $M$, before the Weyl multiplier. It leaves the other orbits to separate arguments such as those in `LeviRemainder`.

`EpsilonData.SplitsAt` relates a function of the global argument on a product test to place factors, the local maps and the set of contributing places. `localized_eq` uses vanishing outside that set and `LocalValues.sum` on the set. At an index where the weighted map is undefined, `Allowed` provides a zero ordinary factor at another index. Thus the value at each argument is the epsilon extension at its localization. The two sides are linear in the test, so `ProductEvaluation.ext_products` extends this identity to the indicated product span.

`ParabolicTerms.DifferenceFactors` uses the binary splitting and lower comparisons of `DifferenceInput`, the archimedean and descent inputs of `LocalComparison`, and the local values on $V_{\rm fin}(G,M)$. Under these hypotheses `difference_at` proves

$$
 I_M^{\mathcal E}(\gamma,t)-I_M(\gamma,t)
 =\epsilon_M(t)(\operatorname{loc}(\gamma))
$$

on the intersection `twoPlaceZero`. `StableFactors` uses `StableInput` and adds the auxiliary descent of p. 26. `stable_at` gives the analogous identity at each stable argument on the intersection with the transfer kernel, for each datum separately. The principal datum uses the intersection with the local transfer kernel as the weighted domain. The proof uses the spanning result `twoPlaceZero_inf_ker` and `allowed_stable` to handle this restriction.

Finally `difference_block_trace` and `stable_block_trace` substitute these pointwise identities in the coefficient sums, preserving every auxiliary weight. `LocalLifts` supplies cuspidal representatives, and the trace expansion lemmas of `OrbitalTraceValues` identify the resulting sums with the respective hatted traces. No basis sum is interchanged with a place sum and no separate finiteness of the contribution of each place is assumed. The splitting and comparison data, the realization of local maps, relative height surjectivity and the geometric expansions with their trace hypotheses are inputs. The formulas here concern only the fixed Levi block.
