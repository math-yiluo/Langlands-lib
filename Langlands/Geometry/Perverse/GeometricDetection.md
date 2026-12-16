# Detection by all geometric fibres

Let $X$ be a scheme with noetherian underlying space and let $\ell$ be prime. Use the condensed coefficients and geometric fibres of [the middle bounds](Basic.md). In each fibre the geometric field is the chosen algebraic closure of the residue field. `GeometricDetectionStatement` asks for four equivalences.

* A constructible internal module is zero exactly when its fibre at every point is zero.
* A morphism between constructible internal modules is an isomorphism exactly when every fibre map is an isomorphism.
* A bounded constructible complex is zero exactly when every ordinary cohomology module has zero fibre at every point.
* A morphism of such complexes is an isomorphism exactly when it induces isomorphisms on all those fibres.

These are joint detection statements. They make no assertion of faithfulness on derived morphisms.

The formulation is internal to the model in `weil-conjectures` at `a25955cde4f85f67bef3149a6efc3efe20c22132`. It combines the support test in `SixFunctors.ProEtale.ModuleObject.StalkZeroLocus` with finite presentations on the strata in `ConstructibleSheaf.ProEtaleModule.Def`. The rank-zero case of `exists_isOpenImmersion_cokernel_iso_finiteFree` gives the local vanishing criterion. Exact evaluation, constructibility of kernels and cokernels, and detection by ordinary cohomology motivate the remaining tests.
