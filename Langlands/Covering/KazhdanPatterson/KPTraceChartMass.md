# Finite distribution factors relative to the integral box

Fix trace cover data in rank $r+1$, a set $V$ of selected finite places, and `CorrectedPlaces` data for a central character with exceptional set $T_0$. Enlarge to any finite $T$ containing $T_0$. Use Haar measures $p_i$ on the local centres and local covering Haar measures $\mu_z$ in the twisted coordinates at $z\in V$. The latter coordinates must be homeomorphic to the local factors. Use the local topological and Borel hypotheses of `DistributionBlockMassStatement`.

Give positive scalars $b_z$ and a complex function $\beta$ on the finite places. For $z\in V$ require $b_z=\mu_z(\widetilde K_z)\beta(z)$ where $\widetilde K_z$ is the preimage of the ordinary integral subgroup in those coordinates. Elsewhere require $\beta(w)$ to equal `kpTraceUnitScale` for $p_w$ and the full preimage of the integral subgroup. Volumes in these equations are real volumes.

`distributionBlockMass` supplies distinct finite places covering $T$, charts $d_i$, and a common nonzero scalar
$$
 a=\left(\prod_i \mathrm{integralVolume}(d_i)\right)\prod_{w\in T}\beta(w).
$$
For every finite invariant quotient measure and every summand in `traceIndex`, the corresponding `DistributionBlock` value equals $a$ times the selected isotypic character product. The selected factors are the scaled projected Schwartz–Bruhat tests and the remaining finite factors are the corrected units.

## Proof and origin

This refines `exists_distributionBlock` by recording the volumes used in the local calculation. At a selected place `selectedDistribution` gives exactly $b_z$ times the character. At an added place the correction preserves the projection. The splitting base is the ordinary integral subgroup by normalization and `kpNumberFieldIntegralRings_finite_eq`. Applying `kpMap_liftSubgroup` to the base shows that its preimage has volume equal to the number of sheets times the volume of the lifted level. This is the factor in `kpTraceLevelIndicator_distribution` on a representation with a one-dimensional fixed space. The unit contributes the additional central scale. Multiplying the equations in an enumeration of $T$ gives the stated normalization, and extending the selected characters by one preserves their product.
