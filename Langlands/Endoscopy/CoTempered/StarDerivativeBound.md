# Highest derivative bound for the whole packet

`StarDerivativeBoundStatement` isolates an inequality used in the comparison of derivatives in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Lemma C.3.1, pp. 170–171, and Corollary C.4.2, pp. 173–174. It is a derived assertion about the natural multiplicities before division by the factorial.

Let the finite packet $L$ have distinct labels, embedded by $s$ in an ambient spectrum $U$. Write $p_j=s(L.label(j))$ and $e_p$ for the unit vector at $p$. On finitely supported natural multiplicities suppose the derivative $F$ and induction $G$ satisfy `CuspidalDerivative`. Thus $FG=GF+1$, and if $Fe_p$ is nonzero there is a constituent $r$ with $e_p\le Ge_r$. Write $F_{\mathbb C}$ for complex linear extension.

If the divided power of order $k+1$ of $F_{\mathbb C}$ kills $\sum_j e_{p_j}$, then $F^{k+1}e_{p_j}=0$ for every $j$, and for every $q\in U$ one has
$$
\sum_j(F^k e_{p_j})(q)\le k!.
$$
This allows comparison with a signed packet identity in the absence of any prior divisibility hypothesis on the constituent multiplicities.
