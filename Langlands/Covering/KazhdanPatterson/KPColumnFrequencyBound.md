# A common frequency for separated mirabolic samples

In `MirabolicRank`, `frequencyCharacter ψ y` sends a column $c$ to $\psi(y\cdot c)$, and `HasUnitaryKernel` requires each element in the kernel of the cover projection to act by a scalar of norm one.

`KPColumnFrequencyBoundStatement` assumes a smooth representation with unitary kernel and a smooth dual vector satisfying `HasSquareBound`. Fix a column difference $w=\rho(u(d))v-v$, a neighborhood for separating the linear parts and an absolute determinant. In any neighborhood of a prescribed frequency there exists a row $y$ for which
\[
 \sum_i\left|\int \psi(-y\cdot c)\ell(\rho(u(c))\rho(g_i)w)\,dc\right|^2
\]
is uniformly bounded over finite families with those separation and determinant conditions. Haar measure is the product of copies of the given additive Haar measure.

This internal consequence of `kpColumnFourierBound` is proved by `kpColumnFrequencyBound`. Choose an open subgroup of the linear group inside the separating neighborhood whose Levi elements admit lifts fixing $w$. Index samples by the cosets of this subgroup occurring at the fixed absolute determinant and choose one lift per coset. The column functions of these representatives are Schwartz–Bruhat by `kpColumnDifferenceSupport`. Their square integrals have uniformly bounded finite sums by `kpColumnSquareIntegral`. Apply `kpColumnFourierBound` on a compact neighborhood inside the negative of the specified neighborhood, then negate the resulting frequency to obtain the displayed sign.

Separated samples give distinct indices. Multiplication on the right by a lift fixing $w$ allows one to match each linear part to its representative. Two lifts with the same linear part differ on the left by a column shift and a kernel element. By `columnIntegral_shift` and the unitary kernel hypothesis these change the integral only by factors of norm one.
