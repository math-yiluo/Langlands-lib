# A common open set for the three integrals of a maximal move

AGIKMS v3, §§2.1–2.3, uses a length-additive factorization of intertwiners. This module derives a simultaneous convergence statement for the nonarchimedean standard integrals in that factorization. It adapts the proof of `ActualCommonLeviV3.exists_isOpen_subset_tripleFullDomainRegion` in `Langlands.Representation.Plancherel.DynamicCommonLeviTripleDomain` to the crossing condition in `CrossingSupport`.

## General criterion

Let $G$ be connected reductive over a nonarchimedean local field. Suppose the three cocharacters $\psi_0,\psi_1,\psi_2$ have the centralizer of $\chi$, the first two parabolics admit Iwasawa decomposition with the given compact open $K$, and the inducing representation of that Levi is admissible of finite length. Under `CrossingSupport` on the three cocharacters, `CrossingSupport.exists_open_domain` gives a nonempty open set of unramified parameters contained in the three `pairFullDomainRegion` sets for the pairs $(0,1),(1,2),(0,2)$.

Choose a split component of the centralizer and present the first two parabolics using the same maximal split torus so that their Weyl-induced forms agree. The finite-length convergence theorem for each pair supplies a strict threshold. Factor all three cocharacters through the split component. For the first and third pairs every tested root pairs positively with the source cocharacter. For the second pair, transport both signs from the parabolic presentations and apply `crossingSupport_iff` on this split component. Thus a point satisfying the maximum of the three thresholds for all source-positive roots suffices. Nondegeneracy of the form gives such a real point. Extend its positive character to an unramified parameter on the Levi. This proves nonemptiness of the intersection of the three open strict regions, each of which is contained in the corresponding full domain.

## Middle Levi

`CompactModel.tripleDomain` intersects the three full domains for the cocharacters $a\chi a^{-1},\psi,b^{-1}\xi b$ in the middle frame of `Positions`. All three operators use parameters of the Levi of $\psi$. `CompactModel.exists_open_tripleDomain` applies the criterion to a `MaximalMove` with `BlockPairings`. The lifts $a$ and $b^{-1}$ give equality of centralizers on the torus, the compact model gives both Iwasawa decompositions, and `BlockPairings.crossingSupport` gives the sign condition. The conclusion is that the intersection contains a nonempty open set. It does not assert openness of the full domains.
