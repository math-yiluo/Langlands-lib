# Simultaneous bounds on families of column Fourier transforms

`Langlands.KazhdanPatterson.MirabolicRank.KPColumnFourierBoundStatement` uses an arbitrary additive Haar measure $\mu$ on $F^d$ over a nonarchimedean local field, and a unitary additive character $\psi$. Let $f_i$ be a family of complex locally constant, compactly supported functions on $F^d$. Suppose a finite constant bounds

$$
\sum_{i\in s}\int |f_i(x)|^2\,d\mu(x)
$$

for every finite set of indices $s$. In every compact subset $U$ of positive measure there exist a point $y$ and a finite constant bounding

$$
\sum_{i\in s}\left|\int \psi(y\cdot x) f_i(x)\,d\mu(x)\right|^2
$$

simultaneously for all such $s$. No countability hypothesis on the index type is needed.

## Proof

`kpColumnFourierBound` applies the Library's `isSelfDualBicharacter_rowPairing` and `lintegral_enorm_bicharacterFourier_sq`. The same positive Plancherel constant works for every summand, so the integrals of the transformed finite sums have a common finite bound. Each transform is again locally constant by `bicharacterFourier_mem`.

The elementary lemma `exists_point_of_sum_bound` chooses an integer larger than the integral bound divided by the measure of $U$. If the sums were unbounded at every point of $U$, their open strict superlevel sets at this integer would cover $U$. The sets are directed by inclusion because the summands are nonnegative. Compactness would give one finite sum exceeding the integer on all of $U$, contradicting the integral bound.
