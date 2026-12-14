# Scaling a nonsplit orbital measure

This module derives the change of variables needed for transfer directly from right invariance on the [orbit chart](KPRankTwoNonsplitChart.md). Let $\mu$ be the image of any regular right-invariant quotient measure on $F\times F^\times$ under the chart. `rep_mul` shows that right translation by $R(w,b)$ acts by

$$ (t,v)\longmapsto (t/b+w,vb). $$

Thus $\mu$ is invariant under translation in $t$. To compute the effect of scaling $t$, `average` integrates $f(t,v)k(t+w)$ against $d\mu(t,v)\,dm(w)$ for additive Haar measure $m$. Translating the inner integral in $t$ and applying Fubini gives

$$
 \left(\int f\,d\mu\right)\left(\int k\,dm\right)
 =\int k(t)\left(\int f(s,v)\,dm(s)\right)d\mu(t,v).
$$

Compact supports of $f,k$ give compact bounds for both double integrals. `window` supplies a compact clopen neighborhood of zero whose indicator $k$ has positive integral. Applying the formula to $f(bt,v)$ and using additive Haar scaling in the inner integral gives a factor $|b|^{-1}$. Right translation by $R(0,b)$ now gives `chart_scale`,

$$ |b|\int f(t,vb)\,d\mu(t,v)=\int f(t,v)\,d\mu(t,v) $$

for continuous compactly supported complex $f$. Here `dil` is $(t,v)\mapsto(t,vb)$ and the absolute value is residue normalized. The calculation works for every normalization of the quotient measure.
