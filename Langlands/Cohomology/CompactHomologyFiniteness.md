# Finite-dimensional homology from a compact map

`finite_homology_of_compact_middle` concerns a map of short complexes of
complex vector spaces that is surjective on homology. It proves that the
target homology is finite-dimensional when the map on the middle terms is
compact, the middle terms and the source of the target boundary map carry
the stated Fréchet structures, and the indicated differentials are continuous.
This is the step that applies the compact perturbation theorem to the
cocycles in Cartan's proof of cohomological finiteness.
[Cartan, *Un théorème de finitude*, §3](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)

The cycle subspaces are closed kernels, so they inherit complete uniform
structures. The chain map restricts to a compact operator from source
cycles to target cycles, and the target boundary map factors continuously
through the target cycles. `ShortComplex.leftHomologyMapData` identifies
the composite of the restricted map with the quotient onto target
homology. The hypothesis on homology makes this composite surjective.
Thus `finite_quotient_of_compact_map_surjective_mod_range` gives a finite
complex module on the quotient of target cycles by boundaries. The
homology isomorphism for `ModuleCat` transfers this finiteness to the
categorical homology object.
