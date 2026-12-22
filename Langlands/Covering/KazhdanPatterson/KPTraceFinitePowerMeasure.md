# Haar pushforwards under nested powers at a finite place

Let $F$ be a nonarchimedean local field of characteristic zero containing a primitive $n$-th root of unity, where $n=dq>0$. Write $p_i(x)=x^i$ on $F^\times$ and $P_i$ for its image. For any multiplicative Haar measure $\mu$, `KPTraceFinitePowerMeasureStatement` asserts
$$
(p_n)_*\mu=\frac{d}{|d|_F}\,\big((p_q)_*\mu\big)\big|_{P_n},
$$
where $|\cdot|_F$ is the residue-normalized absolute value.

## Proof

`kpTrace_map_pow` uses openness and finiteness of the kernel to obtain a Haar measure on $F^\times$ whose restriction to $P_d$ is $(p_d)_*\mu$. By Haar uniqueness this measure is proportional to $\mu$. Let $U$ denote the integral units. Since $p_d^{-1}(U)=U$, the pushforward gives $U$ mass $\mu(U)$. The compact open index formula `Haar.relIndex_mul_measure` gives the same mass for $U\cap P_d$ under $[U:U\cap P_d]\mu$. This determines the proportionality constant. The equivalence with the units of the valuation ring identifies that index with the index of their $d$-th powers.

`kpTrace_preimage_powers` proves $p_q^{-1}(P_n)=P_d$. Indeed, if $x^q=a^n$, then $x/a^d$ is a $q$-th root of unity, hence a power of the $d$-th power of a primitive $n$-th root. The converse follows by raising a $d$-th power to $q$.

`kpTraceFinitePowerMeasure` evaluates the index by `kpLocalUnitPowerIndex` and the existence of a primitive $d$-th root. Pushing the formula for $p_d$ forward by $p_q$ and using the preimage calculation yields the claimed equality.
