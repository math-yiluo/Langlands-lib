# The real logarithmic pairing on cocharacters at minus one

This is an internal comparison between two models of the real pairing motivated by Mœglin–Waldspurger I.2.3 and I.4.13. `Presentation.pair_half` computes `logPairing` on the image of **any** twisted character cycle under `halfMap`. It equals the phase evaluation pairing on the original cycle. As in `KLogPairing`, the source character group and the relations are free over $\mathbb Z$.

Use additive notation on cocharacters. For a twisted character cycle $z$, put $m=z_2$ and $v=z_1(j)$. The differential condition and the inversion twist give $v=-m-\tau m$ in the character group. In particular $\tau v=v$. With logarithms $f,g$ of the two phases and associated integral forms $l,t$, this gives
$$l(m)-t(v)=2(f(m)-g(v)).$$
`Logs.twice` proves this identity. Exponentiation by the period map gives $(-1)^{l(m)-t(v)}$. Inversion fixes $-1$, so this is the product of the two evaluations of integral forms used in `logPairing`. On the phase side the exponential is the ratio of the phases at $m$ and $v$. Independence of logarithms gives the comparison on cycles.

`weilVariation` evaluates the lift of an anti-invariant character at $-1$ in the complex dual tori. Applying the comparison to the image of each locally constant centralizer cocycle gives `weil_character`, identifying the resulting character of first cohomology with the original phase character.
