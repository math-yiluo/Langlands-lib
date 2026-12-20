# The Lie algebra of a simply connected derived cover

Module `Langlands.Endoscopy.Weighted.DiagramLieCoverLie` proves
`DiagramLieCoverLie.targetMapLinear_injective` (namespace
`Langlands.Endoscopy.Weighted`). Let `k` be a field of characteristic zero, `i : D → G`
the derived subgroup of a connected reductive group and `p : A → D` its simply connected
cover (`IsSimplyConnectedDerivedCover i p`). Then the differential
`Lie.targetMapLinear (p ≫ i) k` on dual-number kernels over `k` is injective.

This is the classical fact that a central isogeny is étale in characteristic zero, so its
differential is an isomorphism onto the Lie algebra of the derived group; the proof uses
only that the kernel is central and that a semisimple Lie algebra has trivial centre.

## Proof

Let `Z` be a tangent vector of `A` with image `1` in `G`.

1. By `IsSimplyConnectedDerivedCover.isCentral_kernel_comp` and `isCentral_kernelι_iff`,
   the point `Z` (a dual-number point of `A`) lies in the scheme-theoretic centre of `A`.
2. Its element centralizer is therefore everything
   (`Lie.elementCentralizer_eq_top_of_mem_center_lie`), and so is its Lie centralizer
   (`Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top`).
3. By `Lie.mem_elementCentralizerLie_iff_adjointDifferential` and
   `Lie.adjointDifferentialLieHom_apply_bracket`, the bracket `⁅Z, Y⁆` vanishes for every
   `Y`, so `Z` lies in the centre of the Lie algebra of `A` (with the Lie algebra
   structure `Lie.instAffineKernelLieAlgebra`).
4. `A` is semisimple (it is simply connected), so its Lie algebra has trivial radical in
   characteristic zero (`Lie.semisimpleLieAlgebraCharZero`). The centre lies in the
   radical, hence `Z = 0`.
