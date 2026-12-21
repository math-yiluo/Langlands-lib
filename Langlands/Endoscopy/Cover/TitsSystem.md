# Gauge coordinates on the L-group of a signed cover

`Langlands.Endoscopy.Cover.TitsSystem` gives the Galois form in Kaletha, *On L-embeddings and double covers of tori over local fields* (2026), §3.3, Definitions 3.3.2 and 3.3.3 and Remark 3.3.4, p. 1242. It uses the twisted product from `Cover.LGroup`. For a torus $T$ split by $K/F$, the coefficient group is $\widehat T=\operatorname{Hom}(X_*(T),\mathbb C^\times)$ with the contragredient Galois action. The formulas make sense on the actual lattices over any field extension even without a splitting hypothesis. `TitsSystemStatement` assumes local constancy of the permutation action of $\operatorname{Aut}_F(K)$ in the Krull topology, so it also treats actions through a finite quotient of the absolute Galois group.

For an index $a$ labeled by $\bar a$, `labelSign` is the dual point $\nu\mapsto(-1)^{\langle\bar a,\nu\rangle}$, using `TransferFactor.tensorPoint`. The products run over indices, preserving multiplicities. A gauge $p$ is recorded by its positive subset. The product `titsValue` for $(s,r)$ uses exactly the indices where $p$ takes signs $(+,-,+)$ on $(a,s^{-1}a,(sr)^{-1}a)$. The product `gaugeChange` for $s$ uses the following two disjoint sign patterns.

| $p(a)$ | $p(s^{-1}a)$ | $q(a)$ | $q(s^{-1}a)$ |
|---|---|---|---|
| $+$ | $-$ | $+$ | $+$ |
| $+$ | $+$ | $-$ | $+$ |

`TitsSystem` packages normalized locally constant cocycles $t_p$ with exactly those values. In gauge $p$ the group `LGroup` is $\widehat T\boxtimes_{t_p}\operatorname{Aut}_F(K)$. Writing $b_{p/q}$ for `gaugeChange`, the transition to gauge $q$ is $(z,s)\mapsto(z b_{p/q}(s),s)$.

`TitsSystemStatement` asserts existence of a gauge and a system, and `Coherent` for every such system. Thus $t_p^2=1$, each $b_{p/q}$ is locally constant, and
$$
t_p(s,r)b_{p/q}(sr)=b_{p/q}(s)\,{}^s b_{p/q}(r)\,t_q(s,r).
$$
The statement includes that the displayed transitions are continuous group isomorphisms with continuous inverses. The transition from a gauge to itself is the identity, and composition agrees with the direct transition up to conjugation by a single dual torus element. This is the system of gauge presentations in Definition 3.3.3, where maps of extensions are taken modulo such conjugation.
