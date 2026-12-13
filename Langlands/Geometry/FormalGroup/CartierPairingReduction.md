# Reducing the Cartier pairing to an injection

Write $M(T)$ for the primitive Witt covectors on a finite commutative group scheme $T$ of $p$-power exponent over a perfect field $k$ of characteristic $p$. Take $W=W(k)$ and $C$ the eventually zero Witt covectors of $k$. Let $D(T)=\operatorname{Hom}_W(M(T),C)$ with the operators `dualF` and `dualV` from `CartierCovectorDual`.

`HasInjectiveComparison` asks for a family of injective $W$-linear maps $b_T:D(T)\to M(T^D)$ commuting with both operators. For $f:T\to U$, the required naturality is
$$b_U(u\circ f^*)=(f^D)^* b_T(u).$$

`PairingReductionStatement` deduces `PrimitiveCartierPairingStatement` from this family, `TorsionEmbeddingStatement W`, `PerfectFieldCovectorStatement p k`, and two length hypotheses for every $T$. The latter require finite length of $M(T)$ and $\ell M(T^D)\leq \ell M(T)$. The reduction separates the construction of the injection from the module argument for surjectivity and the change of coefficients.

This is an auxiliary formulation of the passage to duality in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §§5.2–5.3, pp. 155–160. The dual operators and the final adjunctions use the normalization on p. 155. The injection and the length bound are hypotheses here.
