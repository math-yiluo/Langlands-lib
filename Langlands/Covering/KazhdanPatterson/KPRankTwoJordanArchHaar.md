# The local Haar normalization at the cancelling place

Let $w$ be an infinite place of $F$, $L=F_w$, and $j:L^\times\to I_F$ the single-place inclusion. Write $m_w$ for the place multiplicity. The absolute value used in the idèle measure is $|j(z)|=\|z\|^{m_w}$ by `jordanArchNorm`.

For a measure $\sigma$ on $L$, pull it back along the open embedding $L^\times\hookrightarrow L$, writing $\tau$ for this measure on the units. Define `jordanArchHaar` by
$$
d\eta(z)=|j(z^{-1})|\,d\tau(z).
$$
`jordanArchHaar_weight` gives $|j(z)|\,d\eta(z)=d\tau(z)$ by multiplying the two densities. This normalization allows the idèle weight to recover additive integration when the selected coordinate varies.

If $\sigma$ is additive Haar, `isHaarMeasure_jordanArchHaar` proves that $\eta$ is multiplicative Haar. The embedding takes compact sets to compact sets and open sets to open sets, so $\tau$ is finite on compacts and positive on nonempty opens. The positive continuous density preserves both properties. For $a\in L^\times$, the local scaling theorem `infiniteCompletion_map_mul_left` gives $(a\cdot)_*\tau=|j(a^{-1})|\tau$. Applying the density after this pushforward is the same as weighting by the composed density before pushforward, as shown by `jordan_withDensity_map` using nonnegative integrals. The composed density includes exactly the same constant factor $|j(a^{-1})|$, which cancels and gives translation invariance.
