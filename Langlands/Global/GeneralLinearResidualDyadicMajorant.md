# Dyadic majorants for independent simple poles

`dyadicMajorant n x` is the sum
\[
 F_n(x)=\sum_{j=0}^{n}\frac{8\cdot 2^j}{(1+2^j |x|)^2}.
\]
This auxiliary kernel comes from decomposing a reciprocal distance into dyadic scales down to a cutoff. The factor $(1+|x|)^2$ in the comparison allows use of an integrable kernel even far from the pole. In a rapidly decreasing integral one can absorb that factor in the decay of the other terms.

`base` proves $F_n(x)(1+|x|)^2\ge 1$ from the zeroth term. `pole` proves $F_n(x)(1+|x|)^2r\ge 1$ when $r\ge 2^{-n}$ and $r\ge |x|$. For $r\ge 1$ the base estimate suffices. Otherwise take the largest $j\le n$ with $2^jr\le 1$. Maximality and the cutoff give $2^jr\ge 1/2$, and the denominator at that scale is at most four.

Each summand has the same finite integral by Haar scaling. For a continuous linear equivalence $e:E\to\mathbb R^\iota$ and additive Haar volume on $E$, `product_bound` proves integrability of $\prod_i F_n((e v)_i)$ and bounds its integral by $B n^{|\iota|}$ for $n\ge 1$. The proof transports volume along $e$, uses uniqueness of Haar measure up to a constant, and factors the integral in product coordinates. The resulting power of $n+1$ is bounded using $n+1\le 2n$.
