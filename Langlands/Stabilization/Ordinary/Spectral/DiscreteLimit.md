# Selection in the ordinary discrete trace

This derived step in the separation argument of Arthur, *A stable trace formula III*, §4, pp. 44–46, concerns the ordinary discrete distribution at radius $t$. It uses the global $K$-group, central torus, character, measures and spectral data of `DiscreteSystem`.

Let $r$ be any set in the disjoint union of the unitary duals of the norm-one components. The value `selected L t r g` at the central level test $g$ is the finite sum of the projected traces in which the radius condition on each component is intersected with membership in $r$. The value is preserved under refinement because the norm-one lifts are preserved. Under the translate estimates for $g$, `selected_expansion` gives an absolutely convergent sum
$$
\sum_{\substack{\pi\in D.\mathrm{Support}(t)\\D.\mathrm{tag}(\pi)\in r}}
  a_{\mathrm{disc}}(D.\mathrm{tag}(\pi))\,L.\mathrm{value}(D.\mathrm{tag}(\pi),g).
$$
Indeed the estimates pass to subsets by `TraceFamily.estimated_subset`. The projected expansions use the central and quotient data of each component. Summing first over the components and reindexing the tagged classes gives the displayed formula.

`selected_of_values` applies to a sequence $u_n$ of estimated tests at $L$. On the support, assume that the absolute character values are bounded by those at $g$ and converge in the following sense. The complex character values converge to their initial values on $r$ and to zero elsewhere. Then the discrete traces at $u_n$ converge to `selected L t r g`. The proof writes the restricted sum using the indicator of the selected classes and invokes dominated convergence for sums with the summable bound from `discreteAt_summable_norm`.

For the powers from `DiscretePowers`, `ScalarLaw` means that each component operator satisfies `ArchScalar` on every model in the support, with the prescribed scalar $\beta(\pi)$. The trace-class result for the initial lift and `character_levelPower` give `value_transform`, the factor $\beta(\pi)^n$ on each character. In `discrete_limit` assume the estimates at every exponent, including zero. At classes contributing a nonzero initial character value assume $\beta=1$ on $r$ and $|\beta|<1$ off $r$. The criterion then applies to $u_n=\operatorname{transform}_L(P,n)f$ with $g=\operatorname{input}_L(f)$.

Finally `eventually_discrete_limit` starts with an arbitrary $g$ at level $L$ under the scalar and peak hypotheses. At each sufficiently large place set it finds a refinement and an ambient tuple representing the enlarged $g$. If the sequence at this refinement satisfies the translate estimates, its limit is the selected trace of the original $g$ at $L$. Both the peak bounds and the target value transport along the refinement. The existence of suitable archimedean operators and the translate estimates remain hypotheses.
