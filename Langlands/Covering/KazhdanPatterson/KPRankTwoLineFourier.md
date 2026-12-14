# Decay of oscillatory terms on unitary induction lines

For a family of parameter pairs $v_i(s)$ at the outside places, complex densities $d_i$ on the real axis and frequencies $\xi_i$, `RankTwoMoments.lineFourierSum` takes the sum over $i$ of the Fourier transforms of
$$s\longmapsto w(v_i(s))d_i(s)$$
at $\xi_i$. Here $w$ is a mixed word and the Fourier convention is $e^{-2\pi i s\xi_i}$ with Lebesgue measure. This sum is intended for oscillatory terms in a truncated spectral expansion.

Suppose each pair varies along a `UnitaryLine`, and the densities are integrable with summable $L^1$ norms. For each fixed word the multiplier is continuous and uniformly bounded in $i,s$. Indeed, at each place the sum parameter is a constant multiple of a cosine with absolute value at most two, and the product parameter is a constant of absolute value one. Induction over the word proves the bound, allowing repeated places and negative determinant exponents. Multiplying the densities by the word thus preserves integrability and summability of the norms.

`lineFourierSum_summable` bounds each Fourier transform by the corresponding weighted $L^1$ norm. At zero frequencies `lineFourierSum_zero` gives `LineTrace` with the original lines and densities. When each frequency escapes every compact subset of the real axis, `lineFourierSum_tendsto` applies the Riemann–Lebesgue lemma on each line and dominated convergence for sums. No uniform escape rate is needed.

`LineAsymptotic.of_fourier` applies these two conclusions to expansions consisting of a word-dependent multiple of the truncation parameter, a zero-frequency sum, an escaping-frequency sum and an error tending to zero. The two sums may have different line families. Their densities are fixed across all words. The expansion and the integrability hypotheses for a given trace must be supplied separately.
