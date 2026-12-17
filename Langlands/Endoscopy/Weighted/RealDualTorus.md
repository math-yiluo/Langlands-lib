# Real directions of dual tori

This internal duality statement supplies the passage from real sums to products of connected tori used by J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 163–166, (14), (15), (18) (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). It also gives the real-space test for finite relative index used in (9) and (10).

For the character lattice $Y$ of a complex dual torus write $V=\operatorname{Hom}(Y,\mathbb R)$. For a real subspace $U\subseteq V$, `vanishingLattice` is the subgroup of $Y$ killed by all elements of $U$, and `realSubtorus` is its annihilator in $\operatorname{Hom}(Y,\mathbb C^\times)$. This takes the rational envelope if $U$ is irrational. For a subgroup $S$ of the complex points, `torusDirections` consists of real homomorphisms vanishing on every character trivial on $S$.

`RealDualTorusStatement` asserts the following facts.

* The subtorus of a sum of real subspaces is the product of their subtori. Projection of a subtorus along an integral lattice map corresponds to precomposition of the real homomorphisms (`restrictDirections`). These assertions allow arbitrary real subspaces. Their lattice counterparts use the intersection of two vanishing lattices and the inverse image of a vanishing lattice, respectively.
* For $S$ cut out by a subgroup $A$ of $Y$, the vanishing lattice of its directions is the saturation of $A$. The subtorus of those directions is precisely `dualNeutral D S`, taken with the complex topology.
* If both $R$ and $S$ are defined by such character equations (`IsTorusKernel`), then $[S:S\cap R]$ is finite exactly when the real directions of $S$ are contained in those of $R$. The Lean expression `R.relIndex S ≠ 0` uses zero to encode infinite index.

These statements concern the dual torus alone. No particular identification of the real spaces of different reductive groups is imposed.
