# The local test map and the measured K-space transpose

This module compares the transposition of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.7, p. 134, with the local dual construction of I.5.9, pp. 139–140, using the closed germ quotient of I.5.2. It works with the K-space and auxiliary orbital test spaces of `KTranspose`.

`ArchOrbital.Coefficients` gives a closed embedding of the localized test space into a product of complex lines. `mem_kernel` proves that a global test vanishes in this quotient exactly when it is killed by every continuous distribution supported on the specified set. For the converse, each coefficient is a continuous linear form and pulls back to such a distribution. Consequently `descend` constructs a continuous map on local quotients from a continuous global map whose transpose preserves the supports. This direction only needs the coefficient system at the target.

`KOrbital.geomOver_eq` assumes finite orbit representatives over the specified semisimple sets on each component. It restricts a supported distribution to each component, uses the finite orbit covering to obtain the geometric condition, and recombines by `mem_over`. This includes components with empty intersection. Given coefficient systems for the two local quotients, `sourceDist` and `stableDist` identify the following spaces with the continuous local duals.

* On the K-space the geometric subspace over the chosen semisimple set is tensored with the dual of the common measure line.
* On the auxiliary side the stable subspace is supported over the inverse image of the prescribed locus downstairs and uses the dual measure line downstairs.

For a continuous test transfer with the matching and support data of `KTranspose`, `jetTransfer` applies `descend` to the support theorem for `transferOver`. `transpose_jetTransfer` proves equality of its transpose in the above distribution coordinates with `KOrbital.transferGeom`. Evaluation on global tests is injective, and in those evaluations the equality follows from `transferGeom_coord` and `transferOver_apply`. The closed coefficient embeddings and the finite orbit representatives are hypotheses here.
