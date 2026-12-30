# Integral representatives for restricted products

Consider a local orbit list $O$ on $G/K^\sigma$ with integral subgroup $K$ and Frobenius $\sigma$. The commutative centralizer $J$ acts through an embedding $e$ intertwining an endomorphism $F$ with $\sigma$. Here integrality of a **representative** means membership in $K/K^\sigma$. The Lie test on the coset space is a separate condition.

## Translation within the orbits

Write $x_i$ for the representatives and $z_i$ for the twists. For any family $a_i\in J$, `translate` replaces the pair by

$$
 (e(a_i)x_i,\ a_iF(a_i)^{-1}z_i).
$$

The defect of a translate is obtained by left multiplication by $e(a_i)$ and right multiplication by $\sigma(e(a_i))^{-1}$. Equivariance and commutativity give the displayed formula. Stability of the test, coverage and separation are preserved by translating back. Since the multipliers commute, cancelling $e(a_i)$ proves equality of the two stabilizers in $J$. The twist changes by a boundary, so its class in $J/(1-F)J$ is unchanged.

The function `adjust` chooses a multiplier with integral translate whenever one exists, and takes the identity otherwise. `OrbitFamily.ofLocal` applies this choice independently at each place. Any integral translate of the adjusted representative is an integral translate of the original one. Hence the new family satisfies the normalization required for restricted products at every place. The index sets and stabilizers are unchanged.

## Integral orbits at places with Lang descent

Suppose $b\mapsto b/F(b)$ is surjective on $e^{-1}(K)$. If $x_i$ has representative $g\in K$, then $e(z_i)=g/\sigma(g)$ lies in $K$. Solve $z_i F(b)=b$ in $e^{-1}(K)$. The equality of the two defects gives $e(b)^{-1}g\in K^\sigma$. Thus $x_i=e(b)K^\sigma$ by `integral_base`. Separation now shows that at most one index has an integral representative. Translating by $b^{-1}$ computes its stabilizer as $e^{-1}(K^\sigma)$. This calculation supplies the common level at places where the integral Lang equation holds.
