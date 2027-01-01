# Normalized word comparison for section pairs

`kpPowerNormalizedKernel n j` multiplies a smooth compact ordinary kernel $j$ of rank $r+1$ by the complex scalar $b$ obtained from `kpInfinitePowerScale K (r+1) n`. This is an internal normalization motivated by the denominator of `kpOrbitalWordScale`. Write $a_v$ for the nonnegative ratios of the pushforwards of the selected covering Haar measures to `kpLinearCompletionHaar`, and put $q=(\prod_v a_v)/b$.

`KPTraceCoverData.tensorWordScale_mul_trace` compares two normalizations of the ordinary trace $L_j$ with finite completion tests. Assume the measure projection `ProjectionMeasure`, a nonempty finite set with tame complement, bicontinuous completion identifications compatible with the ground field, positive $r$, Mezo's first assumption, and the indicated local Haar pushforwards. With $z$ given by `tensorWordScale` using archimedean left Haar measure, the identity for every word $l$ is

$$z L_j(l)=q L_{b j}(l).$$

If `KPLinearIndex K r` is empty, both trace sums are zero. Otherwise `tensorWordScale_eq_prod` computes $z$ from an index. Linearity of `kpLinearWordMap` extracts $b$, which is nonzero because the degree is nonzero. This argument needs no nonvanishing hypothesis on any trace.

`KPTraceCoverData.SectionKernelPair.mixed_of_limit` takes a section pair $j,g$, anti-genuine covering tests with local orbital matches, and the quotient, period, central label and compact exhaustion hypotheses of `SectionKernelPair.remainder_limit`. For a fixed word let $P,Q$ be the ordinary and covering class cutoffs, respectively. The ordinary cutoff still uses $j$. Suppose $H,R$ admit the stated genuine block expansions and $J,W$ admit diffuse expansions at a common outside place. The additional limit hypothesis for every word is

$$Q_{\rm rem}(i)-zP_{\rm rem}(i)\longrightarrow q(H(l)+J(l))-(R(l)+W(l))\qquad(i\to+\infty).$$

The section pair limit gives the same left side with limit $T_g(l)-zL_j(l)$, where $T_g$ is the selected covering operator trace. Uniqueness of limits and the normalization identity give $T_g(l)+R(l)+W(l)=q(L_{b j}(l)+H(l)+J(l))$. These witnesses establish `KPMixedBlockIdentity`. The lemma assumes the second limit and the expansions. It does not construct the spectral contributions or assert that every archimedean correlation has such a section pair.
