# Finite compact type by averaging

The Hecke tests in Arthur, *A stable trace formula I*, §1, pp. 13–14, have finite compact type on both sides. `ArchCompact.average` constructs such tests from smooth functions with the prescribed central law and compact support modulo the center. On each component $j$ it integrates
$$
b_j(k_1,k_2) f_j(k_1^{-1} x k_2)
$$
against Haar measure on the product of the two copies of the chosen archimedean compact group. `average_mem` assumes that each continuous weight has finite left translation span. The measure needs no prescribed total mass here.

`orbit` is the continuous function of the two compact variables at $x$. The smoothness result of `HeckeCompactSmooth` applies to their actions. To prove `finiteType_average`, translate $x$ to $p_1 x p_2$. The argument of the orbit function becomes $(p_1^{-1},p_2)(k_1,k_2)$. `CompactHeightAverage.finite_average` with constant multiplier one gives a single finite-dimensional space of functions of $p$ for all $x$. Centrality moves each central factor past the left translation and the scalar character then factors out of the integral.

On a fixed component the preimage of the original closed support under the action is closed. Its projection onto the component is closed by compactness of the pair of acting groups. Outside this projection the integrand vanishes identically, so the projection contains the closed support of the average. Apply the inverse translations to the original compact set of representatives, using the closed embedding of each component to restrict that set. Their union over the finitely many components is compact. Commuting the center through these translations gives the required covering modulo the center.
