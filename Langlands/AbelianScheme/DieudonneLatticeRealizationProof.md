# Realizing a stable Dieudonné lattice by a rational marking

`dieudonneLatticeRealization` proves `DieudonneLatticeRealizationStatement` over a perfect field of characteristic $p$. For a given full lattice $N$ in the rational realization of the divisible group of $A$, stable under Frobenius and Verschiebung, the result gives an abelian scheme $B$ and a rational isomorphism $e:B\to A$. Pullback by $e^{-1}$ takes the integral vectors of $B$ onto $N$.

`LatticeIsogeny.exists_of_stable` applies essential surjectivity of the Dieudonné realization to the integral module on $N$. Comparing it in both directions with the standard integral model and lifting the comparisons gives a pair of maps of divisible groups with both composites multiplication by the same power of $p$.

`LatticeIsogeny.realize` uses `pDivisibleIsogenyRealization` for this pair and rescales the resulting isogenies to construct $e$. It identifies the pullback of each integral vector with the embedding of the lattice model after the map induced by the comparison isomorphism of divisible groups. The latter map is surjective by `LatticeIsogeny.surjective_of_iso`, so the range is exactly the image of the lattice model, which is $N$.
