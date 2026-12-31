# Uniqueness of the inner family and agreement of the two expansions

`descentTriangular` proves `DescentTriangularStatement` by applying the argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.3.4, pp. 790–791 to an arbitrary family $d$ of inner distributions. The recursive coefficients `P.SA` and `P.AE` use VII.1.10(2)–(3), p. 769, including the convention for the principal term.

## Strict induction

Write $T_i(d)(x)$ for `P.transferred` applied to the child values of $d$ at occurrence $i$, evaluated at $x$. Each summand applies a weighted transfer to the sum over a norm fibre. Assume `ParameterPlacesStatement` and `RootComparison`. By VII.1.7(3), p. 765, every parameter in a fibre over a good $x$ is good. Thus equality of the child families at good parameters gives equality of $T_i$ at $x$. In `transfer_eq` this follows by congruence of the sums on each fibre, without any extra assumption on their cardinalities.

Suppose `InnerExclusion` and `Matches P R d`. At an inner occurrence $i$, exceptionality would imply that the triplet is particular, contradicting `InnerExclusion`. Hence for every good $x$ the matching identity gives

$$
A_i(x)=T_i(d)(x)+d_i(x),
$$

where $A_i$ is the invariant coefficient. The principal term occurs with coefficient one. In `step`, assume `Below n` and let the dimension of the simply connected cover at $i$ be less than $n+1$. Every proper child has strictly smaller dimension, hence dimension less than $n$. The hypothesis identifies $d$ with `P.SA` there on all good parameters. After `transfer_eq`, subtracting $T_i(\mathrm{SA})(x)$ from $A_i(x)$ leaves $d_i(x)$. Unfolding the well-founded recursion with `WellFounded.fix_eq` identifies this difference with $\mathrm{SA}_i(x)$.

`unique` starts with the empty range below zero and applies the result at the successor of the dimension of $i$. For any occurrence, `recover` substitutes this equality in the transfers and in the principal term when present. The whole expansion of $d$ then equals `P.AE` on **all** good parameters. Its equality with the invariant coefficient follows from `Matches` on the **nonexceptional** part of that locus.

## The reciprocal family

Assume the intermediate statements and `Realizations` of the target. Fix a good nonexceptional parameter. The realizations supply chambers and torus data, continuity, finite eligible fibres, and the comparisons and strict nonstandard induction hypothesis for each normalized pair and test. Applying `DescentCorrectionStatement` gives the invariant coefficient plus `excess` at every pair. Specializing the local data to the zero test also gives the input of `DescentReciprocalStatement`. Its average formula identifies the expansion of the reciprocal family $B^-$ with the invariant coefficient.

Thus $B^-$ matches throughout the system. Uniqueness identifies `P.SA` with $B^-$ on good inner parameters. By `CentralizerDescentStatement` the original auxiliary distribution $B$ vanishes on the stable kernel. Its scalar multiple $B^-$ does too, proving stability. The preceding recovery argument gives the invariant comparison for `P.AE` at good nonexceptional parameters.

## Criterion for VII.3.3

The original `P.VII33Statement R D` asserts matching for $B$ with the positive component power of VII.3.2, p. 789. If it holds, uniqueness identifies $B$ and $B^-$ with the same recursive family. By the pointwise criterion in `DescentReciprocalStatement`, at every good inner parameter either the fixed component order is one or $B$ vanishes. Conversely this simultaneous condition identifies $B$ with $B^-$ throughout the good inner locus. Substituting $B$ in `recover` and using the nonexceptional comparison proves the original VII.3.3. The equivalence is conditional on the stated realizations and intermediate results. It does not infer individual vanishing from cancellation in a single fibre.
