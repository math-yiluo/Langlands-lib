# Homomorphisms inverse up to a prime-to-p power

`powerInverse` proves `PowerInverseStatement` from
[`ProPIsogeny`](ProPIsogeny.md) for two Hausdorff topological groups $G,H$.
Let $U\le G$ and $V\le H$ be the given open pro-$p$ subgroups. Suppose the
continuous homomorphisms $f:G\to H$ and $g:H\to G$ have composites equal to
the $n$-th power functions, where $\gcd(p,n)=1$.

By [`proPPower`](ProPPowerProof.md), $g\circ f$ is bijective on $U$ with
image $U$, and $f\circ g$ is bijective on $V$ with image $V$. These images
are open, and the pro-$p$ hypotheses give compactness. Thus each composite
satisfies `IsCompactOpenIso` on the corresponding subgroup. This uses the
homomorphism structure of the composites and works for noncommutative groups.

Now $f$ is injective on $U$ by injectivity of $g\circ f$ there. Consider
the open subgroup $W=V\cap g^{-1}(U)$ of $H$. By
[`IsCompactOpenIso.isOpen_image`](HaarTransportProof.md), $(f\circ g)(W)$
is open in $H$. Indeed, the restriction of $f\circ g$ to $V$ is a continuous
bijection from a compact space to a Hausdorff space $V$, hence a
homeomorphism, and $V$ is open in $H$. Since $g(W)\subseteq U$, this open
subgroup lies in $f(U)$. By `Subgroup.isOpen_mono`, $f(U)$ is itself open.
This proves `IsCompactOpenIso f U`. Exchanging the maps and the subgroups
proves `IsCompactOpenIso g V`. Neither direction requires $f(U)=V$.
