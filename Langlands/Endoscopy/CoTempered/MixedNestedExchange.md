# Interchanging the negative segment and its interior

`MixedNestedExchangeStatement` states the general linear interchange used in the even multiplicity argument of [AGIKMS, Theorem C.4.4(2), pp. 175–176](https://arxiv.org/abs/2410.13504v3), applied in §7.6, step (c). For $d=2x+1>2$, the intended segment $\Gamma$ runs from $-x$ to $x-1$ on the chosen cuspidal line. Deleting its low endpoint leaves the centered segment from $1-x$ to $x-1$.

Over a nonarchimedean local field take any increasing segment $\Gamma$ of length greater than one. Let $Y$ be an irreducible head for $\Gamma$ and $S$ one for `Γ.terminal 1 h`, the segment with its first member removed. The normalized upper parabolic products of $S,Y$ and $Y,S$ are equivalent as representations of the same general linear group. `block` uses the two entries of the actual Levi projection and the parabolic half modulus. Its products use the binary tensor of `MixedTwoStages`. `total` and `revTotal` identify both ranks with the degree of the shorter segment plus the degree of $\Gamma$.

The field, cuspidal data and representations use universe zero, as in the available irreducibility theorem for products of unlinked segment heads. The statement includes no classical group or choice of a classical parabolic. The case $d=2$ has empty interior and is handled separately by the identity alternative of `MixedShortExchange.Step`.
