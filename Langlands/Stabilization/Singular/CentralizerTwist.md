# The inner twisting at a rational lift

`CentralizerTwistStatement` makes explicit the inner twisting of centralizers in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.6, p. 394, after (9.6.1).

Let $\psi:J_{\bar F}\to G_{\bar F}$ be an `Elliptic.InnerIdentification` over a field $F$. Let $P\to J$ and $I\to G$ represent the full point centralizers of $y\in J(F)$ and $x\in G(F)$. For any $g\in G(\bar F)$ with $g\psi(y)g^{-1}=x$, the map $\operatorname{Int}(g)\psi$ restricts to an inner identification $r:P_{\bar F}\to I_{\bar F}$. The assertion specifies this restriction on every test scheme over $\bar F$.

In detail, if $\sigma\in\operatorname{Gal}(\bar F/F)$ and $u$ satisfies
$$
\sigma(\psi(w))=u\psi(\sigma w)u^{-1}
$$
for every geometric point $w$, then $\sigma(g)u g^{-1}$ lifts to $v\in I(\bar F)$, and
$$
\sigma(r(z))=v r(\sigma z)v^{-1}
$$
for every $z\in P(\bar F)$. These are the Galois equations in `InnerIdentification`. The result concerns rational points in the same geometric class under an ambient twist. It applies before making the dual-centre comparison and does not require a choice of maximal tori.
