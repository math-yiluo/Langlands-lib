# Ambient abelianization on geometric points

This construction realizes the torus complex for the ambient character in the descent calculation of Waldspurger IV §5.4. It uses the same maximal torus and simply connected derived cover as `AlgebraicFundamentalGroup.Choice`.

`ambientComplex` uses the geometric points of the full inverse image $T_{\mathrm{sc}}$ and the chosen torus $T$, with differential the projection of this pullback to $T$. Both tori carry their Galois actions. Regularity of a cochain in degree zero means local constancy. `ambient` gives the inclusions of these points into the simply connected and ambient groups respectively. Both maps are injective by closedness. The pullback square gives compatibility of the maps and proves that every geometric point projecting into $T$ lies in the image of $T_{\mathrm{sc}}$.

## Representatives

`rep_of_split` starts with a fixed point written $\pi(g)t(v)$, where $t$ is the torus inclusion. For every $\sigma$ one has

$$
\pi((\sigma g)^{-1}g)=t(v^{-1}\sigma v).
$$

The full preimage property therefore gives the degree-zero value $a(\sigma)$ lifting $(\sigma g)^{-1}g$ to $T_{\mathrm{sc}}$. The cocycle identity follows by reversing the order of two commuting torus elements and cancelling in the covering group. Injectivity of both inclusions gives the differential equation and allows local constancy to descend from the orbit map of $g$.

For an algebraically closed Galois extension, `exists_rep` proves existence for every rational element. The geometric central decomposition gives a factorization with a central point. This point belongs to the maximal torus because the torus is its own centralizer. Commuting the central point to the right and using local constancy of Galois orbits gives the asserted representative, with its torus component still central in the scheme-theoretic sense.
