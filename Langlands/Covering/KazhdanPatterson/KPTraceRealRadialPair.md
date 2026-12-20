# A radial pair for the real square comparison

In `Langlands.KazhdanPatterson.KPArchRadial`, `complexifyRealGL` applies the
real inclusion into the complex numbers entrywise. It is a closed embedding
and carries orthogonal matrices to unitary matrices. For a real invertible
matrix $g$ of size $m$, write $T$ for its complexification. The two compactly
supported continuous functions are

* `realSource m c`, given by `realSourceMatrix c` at $T$, the degree-two
  `radialCutoff` at threshold $c$ times the square root of `normalizedWeight 2`,
* `realTarget m c`, given by the degree-one `radialCutoff` at $T$ with the same
  threshold.

These are internal variants of the complex tests in `KPArchAbelPowers`.
The square root is chosen for the real triangular integration formula in
`KPTraceSpinIntegral`. The source matrix function is smooth over the reals
by positivity of the weight on invertible matrices and local vanishing of
the cutoff elsewhere. Compact support on the group follows by restriction
along the closed embedding. Unitary invariance and the inverse identities
for the factors give left and right orthogonal invariance and inversion
invariance of both tests. The source is real and nonnegative, with positive
real part when the degree-two radial height is less than $c$.

`realRadialPair_eq` compares $g,h$ with real singular frames for $u,u^2$
respectively. Complexifying the frame equations gives singular squares
$u^2,u^4$, so the radial heights agree. Multiplying the source at $g$ by
$\sqrt{|\det g|^{m-1}}$ cancels the normalization denominator under the
square root. The radial weight formula then gives the target at $h$ times
$\sqrt{\mathrm{triangularWeight}(2,u^2)}$.
