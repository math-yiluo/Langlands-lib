# Exponential charts on subgroups defined by subalgebras

`Langlands.Endoscopy.Tempered.SubalgebraChartStatement` restricts exponential
coordinates to a subgroup. Let $A$ be a complete ultrametric normed algebra
over a nontrivially normed ultrametric field $F$ of characteristic zero.
Let $Y$ be an $F$-vector space with a topology and $G$ a group with a
topology. Suppose $e$ is an open partial homeomorphism from $Y$ to $G$,
with zero in its source and $e(0)=1$. For a continuous linear map $i:Y\to A$
and a multiplicative homomorphism $\rho:G\to A$ preserving the identity,
assume $\rho(e(x))=\exp(i(x))$ on the source.

Let $S$ be a closed unital subalgebra, $W=i^{-1}(S)$, and suppose a
subgroup $P$ agrees with $\rho^{-1}(S)$ in a neighborhood of the identity.
Then there is an open partial homeomorphism $f$ from $W$ to $P$ with zero
in its source, $f(0)=1$, and on its source the inclusion of $f(x)$ into
$G$ equals $e(x)$ with $x$ in the source of $e$.

This auxiliary statement derives from the uniform small exponential theorem
`smallExponentialSubalgebra`. For triangular subgroups it enables the
modular character calculation used in studying the regular nilpotent orbital
terms in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.
