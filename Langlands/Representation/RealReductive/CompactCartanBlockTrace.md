# Recovering the regular character from weighted compact traces

`compactCartanBlockTrace` gives a regularized version on the exponential slice of the compact character comparison in Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 437–438, (12.20) and Lemma 12.8. Knapp identifies the compact character distribution with the global character on the regular part of the compact subgroup. Here the given regular character is recovered by uniform limits on compact sets lying over regular elements. The argument uses continuity there and the distribution identity on group tests.

Take the compact-equivariant trace class contractions $T_n$ from `exists_compactCartanSmoothing` and a supplied total orthogonal family of finite dimensional irreducible compact subspaces $B_i$. Write $b_{ni}$ for the scalar of the diagonal compression of $T_n$ to $B_i$ from `exists_blockTrace_scalars`. Each row satisfies

$$
\sum_i |b_{ni}|\dim B_i < \infty
$$

by absolute summability of the traces of the compressions of $T_n$ in `hilbertSum_trace_hasSum`. Apply the same Hilbert sum theorem to $\pi(\exp X) T_n$. Its trace is the sum of $b_{ni}$ times the compact characters of $B_i$ at $\exp X$. This proves the claimed uniform convergence by the translated trace limit. Each compact character is bounded by the dimension, and the scalars are bounded by one and tend to one for each fixed summand. Convergence of the unweighted character series is not asserted.
