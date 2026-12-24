# Integrability of a twisted Jordan cutoff

`jordanTwistedIntegral` integrates the twisted test on idèles and an auxiliary space $X$ with measures $|t|\,d^\times t$ and $d\kappa$. At height $r$ and parameter $k$ the test is restricted to $\log|t|\geq\beta(k)-2r$. `integrable_jordanTwistedCutoff` proves integrability for every $r$ when $X$ is compact Hausdorff and second countable with a finite Borel measure, $\beta$ and the character are continuous, and the test on $\mathbb A\times X$ is continuous with compact support.

The following internal bounds explain why the lower cutoff suffices.

* `exists_splitLog_le_of_isCompact` bounds $\log|t|$ above when the adèlic value of $t$ belongs to a compact set $K$. Fix a compact neighborhood $V$ of zero in the adèles. The image $tV$ lies in the compact product $KV$. For additive Haar measure $\rho$, the dilation formula gives $|t|\rho(V)\leq\rho(KV)$ and $\rho(V)>0$.
* `isCompact_jordanIdeleSlice` imposes an additional lower bound $a$ on $s=\log|t|$. Then $s$ ranges in a compact interval. Removing the split idèle of degree $s$ puts $t$ in the norm-one subgroup with adèlic value in a fixed compact set. The compact preimage result `isCompact_preimage_jordanNormOneValue` bounds that factor in a compact set of norm-one idèles. The slice is closed in the compact image under multiplication of the two factors.

For the integral, take $K$ to be the adèlic projection of the support and use a lower bound for $\beta$ on $X$. The cutoff is the indicator of a compact set times a continuous function. The weight is continuous on idèles, so the weighted measure is locally finite.
