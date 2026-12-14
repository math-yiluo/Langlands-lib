# Fixed Haar data in parabolic orbital descent

Let $A$ be a finite-dimensional algebra over a nonarchimedean local field, $M$ the centralizer of an idempotent and $U$ its upper corner. Fix Haar measures on $A^\times$, $M^\times$ and $U$, and a compact open subgroup $K$ of $A^\times$ with the measure induced from $A^\times$. `KPParabolicFactorization` says that the product measure under $(m,z,k)\mapsto m(1+z)k$ is $c$ times the ambient Haar measure. When the parabolic times $K$ covers the group, `kpParabolicFactorization_exists` obtains a finite nonzero $c$ from `idempotentParabolicHaarFactorization`.

For $X\in M$ regular in $A$, use compatible quotient measures and match the right-invariant Haar measures on the two stabilizers by the canonical equivalence. `kpMapParabolicOrbit` computes the image of the product of the Levi quotient measure with the fixed measures on $U$ and $K$ under
$$
([m],z,k)\longmapsto k^{-1}(m^{-1}Xm+z)k.
$$
It is the ambient orbital measure multiplied by $c\,|\det(\operatorname{ad}(X)|_U)|$.

The proof adapts the quotient factorization and fibre calculation in `IdempotentParabolicOrbitalMeasure` to retain the specified Haar data. First pass the factorization identity to the stabilizer quotients. The change of upper coordinate at each Levi conjugate pushes forward the measure on $U$ to the same measure by `idempotentParabolicOrbitChange`. Evaluate this measure at the identity conjugation using `map_upperCornerAdjoint_addHaar`. The inverse determinant factor can then be cancelled since regularity gives an invertible upper adjoint. This keeps the Haar measures and $c$ independent of $X$.
