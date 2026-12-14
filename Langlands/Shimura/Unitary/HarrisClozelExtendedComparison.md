# Trace comparison on enlarging the set of primes

Fix finite sets of rational primes $t\subseteq T$. `IsMatchingExtension` requires the unitary test on each prime of $t$ to be the prescribed product of functions on the factors above it. At a new prime in $T\setminus t$ it requires stable matching on the rational local groups between the regrouped division test and the unitary test. The additional division and unitary entries must also be locally constant and compactly supported.

`exists_regular_trace_multiplier` allows any central simple chart at the chosen split factor over a prime of $t$. It assumes `HasSplitRegularSupport` for the two finite families. Under the remaining hypotheses below it gives the same common multiplier, adelic test properties and trace relation.

`exists_extended_trace_multiplier` assumes the geometric and level hypotheses of `exists_split_trace_multiplier` on $t$, an exceptional split factor over a prime of $t$, and auxiliary Haar measures at the new primes. For the given enlarged set and measures there is a common nonzero scalar for all choices of signature tests, finite tests matching factor by factor over $t$, matching extensions and exceptional pairs as in the theorem. Both restricted tests on the enlarged sets are adelic test functions and integrable. The twisted division trace is the scalar times the unitary trace. The scalar is allowed to depend on $T$.

## Origin and proof

This version of the argument of `HarrisClozelExceptionalComparison` allows the unitary test at a new prime to be given on the entire rational local group. Use `finiteProducts_matching` to obtain the measures on $t$ and take the auxiliary measures elsewhere. The bad places are still covered, and the level conditions away from the enlarged set follow by inclusion. Apply `exists_signature_trace_multiplier` with these measures. Both support conditions follow from `HasSplitRegularSupport.global` at the chosen split factor. The division case applies this theorem using `IsSplitChartPair.hasSplitRegularSupport`. Checking the test conditions and matching separately on the two parts of $T$ completes the proof.
