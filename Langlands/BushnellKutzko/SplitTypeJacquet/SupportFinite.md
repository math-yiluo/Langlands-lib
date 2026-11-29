# Intertwiners of a separated standard type inside `GL_n(𝔬_F)`

Module `Langlands.BushnellKutzko.SplitTypeJacquet.SupportFinite`.

- `J1_le_J0_of_coarsening`: for block functions `blk`, `blk'` on a finite index type over a field
  with a valuative relation, if `blk' q ≤ blk' p` whenever `blk q < blk p`, then `J1 F blk'` lies
  in `J0 F blk`. `coarseBlock_le_of_blkOf_lt` checks this hypothesis for `blk = blkOf B` and the
  two-valued `blk' = coarseBlock B j` of a cut `j`.
- `coarse_decomposition`: every `y ∈ J0 F (coarseBlock B j)` is `l * d * u` with `l`, `u` in
  `J0 F (blkOf B)` and `d ∈ J0 F (coarseBlock B j) ⊓ coarseM F (coarseBlock B j) 1`. This is
  `coarse_factor` for the coarse block function and the cut `1`, whose unipotent factors lie in
  `J1 F (coarseBlock B j)`.
- `mem_J0_of_red_blockTriangular`: an element of `GL_n(𝔬_F)` whose reduction is block upper
  triangular for `blk` lies in `J0 F blk`. Its inverse has the same property, by
  `Matrix.blockTriangular_inv_of_blockTriangular`.
- `mem_J0_coarse_of_intertwines`: let `F` be a nonarchimedean local field and `E` a
  Harish–Chandra datum over `k_F` such that no block among the first `j` carries the label of a
  later block. Let `y ∈ GL_n(𝔬_F)` and let `T ≠ 0` be a linear endomorphism of `E.leviRep` with
  `T (stdType E x v) = stdType E (y x y⁻¹) (T v)` for every `x ∈ J0 F (blkOf E.shape)` such that
  `y x y⁻¹ ∈ J0 F (blkOf E.shape)`. Then `y ∈ J0 F (coarseBlock E.shape j)`.

Proof of the last statement. For `q` in the standard parabolic `P` over `k_F` with
`ȳ q ȳ⁻¹ ∈ P`, where `ȳ` is the reduction of `y`, the integral lift `x` of `q`
(`IntegralReduction.lift`) lies in `J0 F (blkOf E.shape)` and so does `y x y⁻¹`, by
`red_mem_parabolic_iff`. Hence `T` satisfies the hypothesis of
`FiniteMackey`'s `blockTriangular_inv_of_intertwines` for `ȳ`, so `ȳ⁻¹` is block upper triangular for the coarse
block function. By `mem_J0_of_red_blockTriangular`, `y⁻¹`, and therefore `y`, lies in
`J0 F (coarseBlock E.shape j)`.

The statement bounds which elements of `GL_n(𝔬_F)` can intertwine a level-zero type whose labels
are separated by a cut. It serves the Jacquet nonvanishing of C. J. Bushnell and P. C. Kutzko,
*The admissible dual of GL(N) via compact open subgroups* (1993), (8.3.3), printed p. 291, by an
argument that differs from that of the source. It is stated over an arbitrary nonarchimedean local
field and applies in particular over a finite extension of `F`.
