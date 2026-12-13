# Comparison of centralizer volumes

Given a proper group homomorphism $p:G\to D$ and closed subgroups $S,T$ with $p(S)\subseteq T$, let $\Gamma,\Delta$ be discrete subgroups of the ambient groups. Assume that $p$ is injective on $\Gamma$ and maps $\Gamma\cap S$ onto $\Delta\cap T$. These conditions express the rational intersection comparison needed for the volume factors in the simple trace formula.

`kpTrace_centralizer_mass` compares the real masses of $(\Gamma\cap S)\backslash S$ and $(\Delta\cap T)\backslash T$. It assumes compactness of the target quotient, compatibility with counting measures, and that the measure on $S$ pushes forward to that on $T$. The ambient target is locally compact Hausdorff. The conclusion allows a kernel of $p$ on $S$.

The proof derives the result from `kpTrace_quotient_mass`. The restriction to $S$ is proper by closedness and cancellation of the inclusion of $T$ in $D$. The rational intersections are discrete by `discreteTopology_subgroupOf`. The multiplicative equivalence `kpTraceRationalEquiv` on these intersections preserves counting measure by equality of the extended cardinalities of measurable sets and their preimages. This last assertion is `kpTrace_map_count` and only needs measurability of the restricted map.
