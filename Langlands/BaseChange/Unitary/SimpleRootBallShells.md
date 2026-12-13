# Primitive points and the first odd shell

The starting factorizations implement the parity distinction of Casselman (1980), *The unramified principal series of p-adic groups I*, §1, p. 390, (10)–(15), and §3, p. 399. Write $K$ for the hyperspecial group and $J$ for a subgroup used to detect reduction to the identity. The geometric inputs are `IntegralPairs` and `IntegralScaling`.

For a primitive point $x$ on the base root ray, the opposite pair is integral. By `pair_ratio` the product, divided on the left by the chosen representative $n$, belongs to the torus. It also belongs to $K$, so its valuation vanishes. This gives `primitive_factor`, the height-zero factorization with integral opposite factor needed before a two-step translation.

For the indexed root $a$, define $s$ on integral root points by scaling by $\pi^{-1}$. These points lie on the base ray even if $a=2b$. The conjugation $C$ by $ν(\pi)$ sends $s(x)$ to the $\pi$-scaled point in $J$. For a primitive $x$, scale both negative factors by $\pi$. By `scaled_pair`, the new product is the old product multiplied on the right by $c(\pi)$, where $c$ corresponds to the indexed coroot. Thus the torus ratio has valuation one coroot and the opposite factor belongs to $J$. The homomorphism and these two properties are packaged in `exists_long_map`.
