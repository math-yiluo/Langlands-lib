# Two-place representatives of stable Levi classes

Arthur, *A stable trace formula III*, §3, pp. 39–41, (3.10)–(3.13), uses Levi test functions cuspidal at two places after the single-place construction. The following argument concerns a single summand on the stable side.

Fix the measured local stable orbital quotients and subspaces $C_i$ in them. In `cuspProducts` the cusp condition on a test at $i$ is membership of its class in $C_i$. With the regular normalization and lift compatibility of [FullLeviStable](FullLeviStable.md), `cuspidalLevi` is the inverse image under height restriction of the image in the stable quotient of the span of such products satisfying the condition at two distinct places. The two places can vary between products.

Take a projected class $a$ at $v$ and compact classes $b_i$. The lemma `singleClass_factors` lifts the tuple obtained by replacing $b_v$ by $a$ into the factor spaces of [LeviTraceProducts](LeviTraceProducts.md). The product has the prescribed regular values by `LeviEpsilon.regular_product`. Splitting off $v$ and applying injectivity of `leviRead` identifies the resulting class with [singleClass](StableLeviSingle.md) on the full product, before restriction.

If the updated tuple lies in the prescribed subspaces at two distinct places, these same lifts meet the pulled-back test conditions there. Restricting their product gives the required representative, proving `singleClass_mem`. The argument is conditional on the choice of $C_i$ and does not prove that any particular local map preserves cuspidality.
