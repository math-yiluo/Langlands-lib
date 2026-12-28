# Recovering a real strip from estimates at positive radii

Arthur, *A stable trace formula III*, §4, Lemma 4.1 (pp. 44–45) uses a uniform real strip on the support of discrete distributions under multipliers. The argument here derives such a bound for a finite scalar expansion from a growth estimate. Arthur's proof uses uniform compact types, the Plancherel formula and unitary classification. The present implication has different hypotheses.

`PointwiseEstimate` asks for $k,r\geq0$ and, at each $t>0$, a constant $C_t$ such that
$$
  |B_t(g)|\le C_t e^{kN} U
$$
for smooth invariant tests supported in a ball of radius $N>0$, whenever $U>0$ bounds $|\widehat g|$ on the whole Hermitian strip of width $r$. The transform uses Euclidean volume and positive exponent. `Estimate.pointwise` deduces this from `TailEstimate`'s `Estimate` for the same family by taking cutoff $t/2$ and the singleton $\{t\}$. The latter hypothesis models *A stable trace formula I*, §3, (3.3), pp. 37–38. Proposition 3.1 there concerns the full $I_t$. No inference from an estimate for a full distribution to one for its discrete part is made here.

Assume `FiniteExpansion Z B d`, so the coefficients at each nonnegative radius have finite support in distinct Hermitian orbits. `FiniteExpansion.bound` proves
$$
 t>0,\quad d_t(\omega)\ne0\quad\Longrightarrow\quad
 \|\Re z_\omega\|_{\rm op}\le k+r.
$$

* `PointwiseEstimate.orbitShift` applies the estimate to $g_{n,v}(x)=\sum_{w\in W}g(x-nwv)$. The support radius grows to $N+n\|v\|$. The transformed test is $\widehat g(z)\sum_w e^{z(wv)n}$. On the strip the extra factor has modulus at most $|W|e^{nr\|v\|}$, so the evaluation is bounded by $K e^{n(k+r)\|v\|}$ with $K$ independent of $n,v$.
* Use `Representatives.finite_filter` on the support at $t$ to choose $g$ annihilating all labels except $\omega$, with $\widehat g(z_\omega)\ne0$. Every orbit shift keeps these zeros. Divide the evaluation bound by $|\widehat g(z_\omega)d_t(\omega)|$ to bound the sum of powers at $z_\omega$.
* `norm_le_of_pow_sum` bounds each base, including the identity term, by $e^{(k+r)\|v\|}$ despite possible cancellation. Using $v$ and $-v$ gives the operator norm bound.

`FiniteExpansion.strip` takes the maximum with a bound on the finite support at radius zero. This step requires no estimate there. The result is uniform over all nonnegative radii. Establishing the expansion and growth bound for a particular automorphic family remains a separate problem.
