# The direct image of the normalization quotient

`Langlands.AlgebraicGeometry.normalizationQuotientDirectImage` proves
`NormalizationQuotientDirectImageStatement`, the local freeness assertion in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 5.1.2 (1),
together with the specified base change compatibilities. Write $y:Y\to S$ for
the family, $\xi:Z\to Y$ for its simultaneous normalization and
$Q=\operatorname{coker}(\mathcal O_Y\to\xi_*\mathcal O_Z)$.

The proof works over an arbitrary base. It uses `simultaneousNormalizationFibers`
for finiteness of $\xi$. The module [Support](Support.md) shows that the
scheme-theoretic support $i:D\hookrightarrow Y$ of $Q$ is finite over $S$.
The scheme-theoretic support theorem gives a quasi-coherent module $N$ on
$D$ with $i_*N\simeq Q$. In particular $y_*Q\simeq (yi)_*N$ is quasi-coherent.

For each $s\in S$, [Neighborhood](Neighborhood.md) produces affine opens
$U\ni s$ in $S$ and $V\subseteq y^{-1}U$ in $Y$ such that
$i^{-1}V=(yi)^{-1}U$. Restriction from $y^{-1}U$ to $V$ is therefore an
isomorphism on sections of $i_*N$, hence also of $Q$ by naturality.
`projective_transfer` checks linearity over $\Gamma(U,\mathcal O_S)$.
By [Sections](Sections.md), the sections of $Q$ on $V$ are finite projective
over this ring. This proves the same assertion for the sections of $y_*Q$ on $U$.

`finite_basis` applies the affine construction of
`Modules.FiniteProjectiveAffineLocalBases` on the chosen neighborhood of each point.
It identifies the sections with those on the spectrum of the coordinate ring,
uses `DerivedSections.exists_freeNeighborhood_of_finite_projective`, and transfers
the resulting finite free chart to its open image. The corresponding local
generators witness both local freeness and finite type. The rank may vary
between open sets.

Finally [BaseChange](BaseChange.md) applies to $Q\simeq i_*N$ and the affine
morphisms $i$ and $yi$. It identifies the canonical direct image comparison
as an isomorphism. Its separate cokernel comparison supplies the isomorphism
between the pulled back quotient and the quotient of the new normalization,
including the required equality after the quotient projection.
