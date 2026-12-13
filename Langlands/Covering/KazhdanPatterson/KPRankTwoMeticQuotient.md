# Generic quotients of metic representations of GL₂

`KPRankTwoMeticQuotientStatement` is a consequence of the generic segment classification and the association theorem for cuspidal induction. It addresses a feature of `IsKPMeticRepresentation` in `KPGlobalLiftStatement`. Its inducing blocks are irreducible, but their normalized product need not be irreducible.

Let $K$ be a characteristic-zero nonarchimedean local field, $n$ a natural number and $\psi$ a unitary additive character of $K$. Suppose $\tau$ and $\pi$ are complex representations of $\mathrm{GL}_2(K)$ on carriers in `Type`, with $\tau$ metic for $n$ and $\pi$ generic for $\psi$ in the sense of `Whittaker.IsGeneric`. If there is a nonzero intertwiner $\tau\to\pi$, then $\pi$ is metic for $n$.

## Proof of `kpRankTwoMeticQuotient`

Realize $K$ as a p-adic field using the characteristic of its residue field. Write $X$ for the normalized product presenting $\tau$. The map $X\to\pi$ is onto because genericity includes irreducibility. Apply `genericSegmentProductExhaustion` to write $\pi$ as a normalized product of segment heads.

* With one segment, `segmentSpecialEssentialSquareIntegrability` and the single-block equivalence give essential square integrability of $\pi$. The scalar character of $X$ is the product of those of the metic blocks. It descends to $\pi$ by surjectivity and is trivial on $\mu_n(K)$ factor by factor. The single block $\pi$ now witnesses meticity, using `isEssentiallySquareIntegrable_iff_padic` to translate the square-integrability predicate.
* With more than one segment, we show that $X$ is irreducible. If $X$ has one block, the single-block equivalence suffices. Otherwise both partitions of two have only blocks of size one. Admissibility and the absence of proper standard parabolics in rank one give supercuspidality of these irreducible blocks. By `glCuspidalTensor` the corresponding Levi actions are cuspidal and irreducible. The nonzero intertwiner between their inductions gives association by `cuspidalInductionAssociation`, hence equal multisets of simple factors. In particular $X$ has length one because $\pi$ does. The original intertwiner is therefore an equivalence, and the original metic data present $\pi$ as well.
