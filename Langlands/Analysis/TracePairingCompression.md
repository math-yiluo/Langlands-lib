# Absolute sums of compressed trace pairings

For a trace-class operator $S$ on a complex Hilbert space, let $c$ be a
bound for the trace pairing in the sense of `HasTracePairingBound`.
`HasTracePairingBound.pairing` realizes $T\mapsto\operatorname{tr}(TS)$
as a bounded complex linear functional by trace linearity and this bound.
For closed subspaces $W_i$ let $P_i$ denote orthogonal projection with
codomain $W_i$, and $J_i$ the inclusion. Rectangular cyclicity gives
$$\operatorname{tr}(J_i T_i P_i S)=\operatorname{tr}(T_i P_i S J_i).$$

Suppose the $W_i$ are pairwise orthogonal and $s$ is any finite set of
indices with $\|T_i\|\le b$ on $s$, where $b\ge 0$.
`sum_norm_compression_le` proves
$$\sum_{i\in s}|\operatorname{tr}(T_i P_i S J_i)|\le bc.$$
Indeed `norm_sum_blocks_le` bounds the norm of the sum of the extensions
$J_i T_i P_i$ by $b$. Orthogonality adds the squares of the output norms
and Bessel's inequality bounds the summed squares of the projected inputs.
For each trace $z$ replace its multiplier by the multiplier times $|z|/z$,
taking zero at zero. The block bound is preserved, and applying the
functional to the sum gives the sum of the absolute traces.

This is an internal consequence of trace cyclicity and orthogonal projection
estimates. It can be used separately at each parameter of an operator field
without a uniform choice of Hilbert–Schmidt factors.
