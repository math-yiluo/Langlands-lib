# Uniform trace bounds for separators

`WeightedTrace.boundedSeparator` normalizes a separator in a complex algebra.
In a distinguished representation $ψ$ the element $r$ acts by zero. In a
family of finite-dimensional inner product representations $φ_i$, suppose
$s$ acts by the adjoint of $r$ and satisfies $\|φ_i(s)x\|≤C\|x\|$ uniformly.
The conclusion supplies an element acting by one under $ψ$, by zero wherever
$φ_i(r)=1$, and with trace bounded in absolute value by three times the
dimension in every $φ_i$. The distinguished representation needs no norm.

Take $c=(1+C^2)^{-1}$ and $t=1-csr$. Writing $R=φ_i(r)$, the squared norm
of $(1-cR^*R)x$ is

$$\|x\|^2-2c\|Rx\|^2+c^2\|R^*Rx\|^2≤\|x\|^2,$$

since $cC^2≤1$. Thus every positive power still acts by a contraction.
Choose $m$ with $d=(1-c)^m<1/2$. Then $h=(t^m-d)/(1-d)$ has the claimed
special values, since $R=1$ implies $R^*=1$. Each diagonal entry of
$φ_i(h)$ in an orthonormal basis has absolute value at most
$(1+d)/(1-d)≤3$ by Cauchy–Schwarz. Summing gives the trace estimate,
including when the representation has dimension zero.

This elementary construction provides the uniformity needed for
[finite Hecke separators](KPWeightedHecke.md).
