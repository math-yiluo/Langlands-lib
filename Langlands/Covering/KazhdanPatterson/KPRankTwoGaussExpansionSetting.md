# The local data of the rank-two Gauss sum expansion

`SectionData D S` bundles the local data of §II.3 of Kazhdan–Patterson that the evaluation of the local integrals uses, for a cocycle datum `D` with coefficients `rootsOfUnity n K` and a finite set `S` of finite places. Its fields are:

- the levels `L : KPRankTwoWhittakerLevels D S`, the hypothesis `hB` placing the adelic inducing torus in the preimage of the Borel subgroup, the character `ωStar` of the adelic inducing torus, and an injective character `ε` of the coefficients (`hεinj`) with `ωStar (inl a) = ε a` on the central coefficients in the torus (`hε`);
- the functions `F v` on the local covers, the homomorphisms `u v` lying over the upper unipotent matrices (`hu`), and the elements `w₀ v` lying over the Weyl permutation matrix (`hw₀`);
- `hFtorus`: `F_v(x g) = (ω_* μ)_v(x) F_v(g)` for `x` in the local inducing torus, at every finite place;
- `hFright`: `F_v` is right invariant under the local level `KPRankTwoWhittakerLevels.localLevel D L v`;
- `hFunip`: `F_v(u_v(x) g) = F_v(g)`;
- `hL`: `ωStar` is trivial on the levels (`IsTrivialOnKPRankTwoWhittakerLevels`);
- `hF1` and `hw₀L`: outside `S`, `F_v(1) = 1` and `w₀ v` lies in the lifted integral level.

The proof of Theorem II.3.3 (`KPRankTwoWhittakerGaussExpansionProof`) builds a `SectionData` from the hypotheses of `KPRankTwoWhittakerGaussExpansionStatement`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
