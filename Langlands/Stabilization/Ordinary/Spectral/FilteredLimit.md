# A fixed multiplier after truncation

`Multiplier.LeviEstimate.filtered_limit` is a variant of the limit argument for Arthur, *A stable trace formula III*, §4, Proposition 4.2 (p. 45). Following the strip bound of Lemma 4.1 (p. 44), the multiplier comparison in (4.3)–(4.4) on pp. 48–49 leads to limits (4.5) on p. 50 and (4.6) on p. 53. Lemma 4.3(a),(b) on p. 54 supplies the Schwartz densities used to evaluate these limits on pp. 60–61. The additional convolution here allows exact interpolation on a finite set of discrete characters determined by the truncation.

Suppose the family $B_t$ satisfies `LeviEstimate` at a radius $\tau$ on a strip of width $r$, with exponential rate $k>0$. Fix `Selection` on this strip, with tests $a_n$ realizing powers of a peaking transform. There is a finite set $S$ of nonnegative radii containing $\tau$ such that, for each smooth invariant test $g$ supported in a ball of positive radius,
$$
  \lim_{n\to\infty} \sum_{t\in S} B_t(g*a_n)=0.
$$
`Selection.filteredPower` denotes $g*a_n$ for complex multiplication and Euclidean volume. The set $S$ is chosen before $g$. The limit is pointwise in $g$.

Choose a cutoff at least as large as the one for the powers and take the approximation in `LeviEstimate` there. Two arguments give the limit.

* `Selection.error_filtered` applies `Selection.error` to the error after convolution. If $g$ is supported in radius $L$ and its transform is bounded on the strip by $T>0$ (by `transforms_bounded`), the support radius increases by at most $L$ and the tail bound gains a factor $T$. The new constant is $C e^{kL}T$.
* `LeviFamily.filtered_limit` uses `exists_heightDensity` and `atZero_eq`. The restriction of the transform of $g$ to each affine family is Schwartz. Multiplying the density by this restriction gives an integrable function to which `integral_limit` applies. This uses the finite orbit and the positive dimension of the twisting space.

In the pairing of Lemma 4.3 (pp. 54–55), write $\lambda(X)=2\pi i\langle X,\xi\rangle$ in Euclidean coordinates with volume measure. As in `HeightDensity` and `LeviSelection`, the multiplier restricted at $\nu+\lambda$ transforms to the height variable $X$ with kernel $e^{-\lambda(X)}$. The height expansion at $-X$ thus gives a density $D(\xi)$ with kernel $e^{+\lambda(X)}$ on the original height functions. The pairing for the convolved test is
$$
  \int D(\xi)\,\widehat g(\nu+\lambda)\,\widehat{a_n}(\nu+\lambda)\,d\xi,
$$
with no complex conjugation. These hats denote the positive-exponent Fourier–Laplace transform.

Sum the finitely many Levi limits and add the error. The argument assumes the estimate including its finite Schwartz expansions, and makes no claim that particular automorphic distributions satisfy it.
