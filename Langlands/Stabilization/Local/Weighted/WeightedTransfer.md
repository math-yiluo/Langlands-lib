# Transfer sums for integrals and germs

These are the linear operations in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.10(8), II.1.12, II.2.4(1) and II.2.6(2). Fix the group data, a Levi datum, the system of functions where applicable and compatible Haar coordinates.

## The transferred sum

An entry `WeightedTransfer B W` consists of an ambient matrix endoscopic datum, a target test space representing the stable tests, and a linear map $T_i$ from the invariant quotient `B.Q` to this stable quotient. `Matching.IsTransfer` requires the specified matching equations on regular orbital evaluations. The transfer of distributions is the transpose of $T_i$.

Let `m` be the index of the Levi datum as in `matrixCenterIndex`. Given the smaller stable integrals $S_i$ on the stable tests, `endoscopicWeighted E m S` is the map

$$\delta\longmapsto\sum_i i_{M'}(G,G'_i)\,{}^tT_i(S_i(\delta)).$$

The factor uses `endoscopicFactor` with `m`, the ambient index of the entry and its ellipticity predicate. The finite family is supplied on the effective parameters in the center coset of II.1.12. It must include the contributing terms with their multiplicities. When the identity term occurs, the application must supply its stable form as in II.1.12. This is the operation on a single source datum, before passage to all invariant distributions.

In `stableWeighted E I S`, take only the nonidentity parameters of II.1.10(8) and Levi index one. The result is $I$ minus the transferred sum. This is one step of the dimension recursion, with the smaller stable functionals already given on stable tests. `stableWeightedGerm` and `endoscopicWeightedGerm` apply the same operations to the corresponding germ representatives and take their classes in the specified source filter.

## Coordinates and scope

`Dist A` is the ambient source dual. In applications the maps are evaluated on the prescribed stable geometric subspace, using linear extensions to write them on the full dual. `weightedWithMeasures` restores the measure lines to any such expression in fixed coordinates. It uses `HaarLine.distCoord` for $D\otimes\mathrm{Mes}(M(F))^*$ and `HaarLine.testCoord` for $I(\tilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$, where the two Haar measures are the ones used to express the input map.

The choice of indices and their relation to the Levi, the realization of the stable quotients, matching rows and Haar normalizations are inputs to these operations. They do not assert existence of transfer, invariance under a change of data or the stability theorem of II.1.10.
