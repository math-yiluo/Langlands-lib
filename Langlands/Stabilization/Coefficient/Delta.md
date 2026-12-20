# The central indices in Mœglin–Waldspurger VI.6.2

`DeltaStatement` gives the index calculation in the rewriting of $\delta$ on printed pp. 706–707 of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue II*, starting from the central factors of VI.5.1, p. 693. It uses an elliptic datum with [global centre coordinates](Global.md).

In the [matrix notation](Geometry.md), let $U=Z(\widehat G)^\Gamma$, $V=Z(\widehat H)^\Gamma$, $T=U^0\cap Z(\widehat H)$ and $c(S)=[S:S^0]$. Form the subgroups $R=\widehat H U^0$ and $B=\widehat H U$. The statement asserts
\[
 T=U^0\cap V,\qquad V^0\subseteq U^0,\qquad T^0=V^0,
 \qquad U\subseteq\ker(\mathrm{Aut}_{\widehat G}(H)\to\mathrm{Out}(H)).
\]
It asserts positivity of $c(T)$, $b=[V:V\cap U]$ and $[B:R]$, hence finiteness of the corresponding indices. With the rational-valued definition $\delta=c(U)c(V)^{-1}c(T)$ the two asserted rewritings are
\[
 \delta=\frac{c(U)}{[V:V\cap U^0]}=\frac{[B:R]}{b}.
\]

The first denominator comes from cancelling the common identity component of $T$ and $V$. The second expression separates the contribution of passing from $U^0$ to $U$. Indeed $U\cap\widehat H=U\cap V$, so $[B:R]=[U:U^0(U\cap V)]$. This explains why dividing by the component order of the automorphisms modulo $\widehat H$ will leave the **inverse** of the barred centre order $b$ and the **inverse** of the index of $B$ in the automorphisms. The determinant is independent of this calculation.
