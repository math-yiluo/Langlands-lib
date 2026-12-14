# Descent of restricted products of tests

Let $R$ be a restricted product of topological groups $G_i$ with levels $K_i$. Suppose $p:R\to H$ is a group homomorphism and a topological quotient map, and that $p(z)\in Z(H)$ implies $z_i\in Z(G_i)$ for all $i$. The reverse implication follows from surjectivity (`IsKPTestQuotient.central_image`). The predicate `IsKPTestQuotient` also requires a continuous character $\Omega$ on $Z(H)$ whose restriction via each single coordinate is the given local character $\omega_i$.

For an `IsKPRestrictedTest` with these local characters, `IsKPTestQuotient.descend` constructs an `IsKPFullTest` on $H$ with character $\Omega$, whose pullback is exactly `kpRestrictedTest`. This gives a way to pass from local factors to the full central averages of `KPFixedCentreRealization`.

For a tuple $z$ with central coordinates, truncate it to finite sets by putting the identity elsewhere. The truncations converge to $z$ in a single space of the defining system for the restricted product topology. By induction on finite sets the character on their images is the product of the corresponding local values. Continuity therefore gives convergence of these products to $\Omega(p(z))$. For each $g$, the finite product formulas for the tests at $zg$ and $g$ both hold for every sufficiently large finite set. Local equivariance and uniqueness of limits give
$$F(zg)=\Omega(p(z))^{-1} F(g)$$
for the product $F$ upstairs (`IsKPTestQuotient.equivariant`).

In particular $F$ is constant on fibres of $p$. Evaluating along a section gives the desired function downstairs. Its continuity follows from the quotient topology, central equivariance follows by lifting, and a compact set bounding the support modulo centre is furnished by the image of the one in `IsKPRestrictedTest.compact`.
