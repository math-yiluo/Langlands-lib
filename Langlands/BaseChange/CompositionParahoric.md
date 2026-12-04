# Parahoric subgroups of block shapes and the rotation `ζ`

`Langlands.BaseChange.CompositionParahoric` proves
`compositionParahoric : CompositionParahoricStatement`, together with the lemmas it collects.

## Setting

`F` is a non-archimedean local field with integer ring `𝒪[F]`, maximal ideal `𝓂[F]` and a
uniformizer `ϖ` (`hϖ : Irreducible ϖ`); `n = m + 1`. A block shape `B : BlockShape (m + 1)`
is an ordered composition `(α_1, …, α_t)` of `n` (`t = B.length`), and `blockIndex B k` is the
block containing the coordinate `k`.

The Library's `J0 F (blkOf B)` (module `Langlands.BushnellKutzko.SplitTypeJacquet.IntegralOrder`)
is the group of `g ∈ GL_n(F)` such that `g` and `g⁻¹` have integral entries and entries in
`𝓂[F]` below the block diagonal (`InOrd`). By `red_mem_parabolic_iff` it is the preimage in
`GL_n(𝒪)` (`Kint F m`) of the standard upper block parabolic subgroup `B.parabolic 𝓀[F]` of
`GL_n` over the residue field, under reduction `red F m`.

## Definitions

- `compositionJump B k = t − 1 − blockIndex B k`, the number of blocks after the block of `k`.
- `compositionChain hϖ B` is the Library's `LatticeChain.blockChain` for this jump function, with
  period `t` (`period_compositionChain`). By `mem_compositionChain`, its lattice of index `i ∈ ℤ`
  consists of the vectors `v` with `i ≤ compositionJump B k + t · ord(v_k)` for every nonzero
  coordinate `v_k`. For `0 ≤ i < t` these are the vectors with integral coordinates whose
  coordinates in the last `i` blocks lie in `𝓂[F]`, and the lattice of index `i + t` is `ϖ` times
  the lattice of index `i`.
- `rotationEquiv hϖ m` is the linear automorphism of `F^n` with `(ζ v)_k = v_{k+1}` for `k < m`
  and `(ζ v)_m = ϖ v_0` (`rotationEquiv_apply`, using the weight `rotationWeight m ϖ`, equal to
  `ϖ` at the last coordinate and to `1` elsewhere). `rotationUnit hϖ m` is this automorphism as a
  unit of `End_F(F^n)`, and `iwahoriRotation hϖ m ∈ GL_n(F)` is its matrix: ones on the
  superdiagonal, `ϖ` in the lower left corner and zeros elsewhere.
- For `s ≤ n`, `shiftCoord hs k` is `k + s` reduced modulo `n` into `{0, …, m}`, and
  `shiftExponent s k` is `0` if `k + s < n` and `1` otherwise.
- `IsShiftPeriodic B s t'` says that adding `s` to a coordinate `k` with `k + s < n` raises its
  block index by `t'`, and that if `k + s ≥ n` then the block index of `k + s − n` plus `t` equals
  the block index of `k` plus `t'`.

## Statement

`CompositionParahoricStatement` says: for every such `F`, `ϖ`, `m` and block shape `B` of `n`,

1. an element `g ∈ GL_n(F)`, acting on `F^n`, lies in the unit group `U(𝔄) = unitFiltration 0`
   of the lattice chain `compositionChain hϖ B` if and only if `g ∈ J0 F (blkOf B)`;
2. `ζ^n` is the scalar matrix `ϖ · 1`;
3. if `s ≤ n` and `IsShiftPeriodic B s t'` holds, then
   `ζ^s g ζ^{−s} ∈ J0 F (blkOf B) ↔ g ∈ J0 F (blkOf B)` for every `g ∈ GL_n(F)`.

The module also proves `toLin_mem_unitFiltration_zero_compositionChain_iff_red` (the unit group of
the chain is the preimage of `B.parabolic 𝓀[F]` in `GL_n(𝒪)`) and, for the shape with all blocks of
size one, `isShiftPeriodic_singletons` (it is periodic for every `s`, with `t' = s`) and
`iwahoriRotation_pow_conj_mem_iwahori_iff` (`ζ^s` normalizes the Iwahori subgroup
`J0 F (blkOf (BlockShape.singletons n))` for every `s ≤ n`).

## Proof

Order and unit group. The standard basis splits the chain (`compositionChain_splits`), and the
index of the basis vector `e_k` in the chain is `compositionJump B k`
(`index_basisFun_compositionChain`), which lies in `[0, t)`. The Library's
`LatticeChain.mem_endFiltration_iff_integral_entries`, at depth zero, then says that an
endomorphism lies in the chain order `𝔄` exactly when its matrix has integral entries and the
entry in row `p` and column `q` lies in `𝓂[F]` whenever the jump of `p` is smaller than the jump of
`q`, that is, whenever `p` lies in a later block than `q`. This is `InOrd (blkOf B)`
(`mulVecLin_mem_order_compositionChain_iff`). Since `U(𝔄)` consists of the units `g` with `g` and
`g⁻¹` in `𝔄` (`LatticeChain.mem_unitFiltration_zero`), part 1 follows; with
`red_mem_parabolic_iff` it gives the description by reduction.

Powers of `ζ`. Induction on `s` gives `(ζ^s v)_k = ϖ^{shiftExponent s k} v_{shiftCoord k}` for
`s ≤ n` (`rotationUnit_pow_apply`): one more application of `ζ` moves the coordinate by one and
multiplies by `ϖ` exactly when the shifted coordinate passes the last one. For `s = n` every
coordinate returns to itself with exponent `1`, so `ζ^n v = ϖ v` (`rotationUnit_pow_card`), and
comparing the linear maps of the matrices gives part 2 (`coe_iwahoriRotation_pow_card`).

Normalization. If `B` is periodic under `s` and `t'`, then
`compositionJump B k + t · shiftExponent s k = compositionJump B (shiftCoord k) + t'`
(`compositionJump_shiftCoord`). Since `ord(ϖ^e x) = e + ord x` and `shiftCoord` is surjective,
the membership criterion of the chain shows that `ζ^s` maps the lattice of index `i` onto the
lattice of index `i + t'` (`rotationUnit_pow_mem_compositionChain_iff`), so `ζ^s` lies in the
stabilizer `𝔎(𝔄)` of the chain (`rotationUnit_pow_mem_stabilizer`). Part 3 of the Library's
`Langlands.BushnellKutzko.normalizer` identifies `𝔎(𝔄)` with the normalizer of `U(𝔄)` in
`Aut_F(F^n)`. Transporting through `Matrix.GeneralLinearGroup.toLin` with part 1 gives part 3
(`iwahoriRotation_pow_conj_mem_J0_iff`).

Iwahori case. For `BlockShape.singletons n` the block index of a coordinate is the coordinate
itself (from `blockIndex_index` and `BlockShape.singletons_index`), so both periodicity
conditions are equalities of natural numbers.

## Relation to the source

Waldspurger defines, for `α = (α_1, …, α_t)`, the lattices `L^α_i = L_{α'_i}` with
`α'_i = α_{t+1−i} + ⋯ + α_t` for `0 ≤ i < t` and `L^α_{j+kt} = ϖ^k L^α_j`, where `L_i` has `n − i`
coordinates in `𝒪` followed by `i` coordinates in `𝔭`. This is the lattice of index `i` of
`compositionChain hϖ B` described above. His parahoric subgroup `I_α` is the preimage in
`K = GL_n(𝒪)` of the standard parabolic subgroup of `GL_n(𝔽_q)` with Levi subgroup
`GL(α_1) × ⋯ × GL(α_t)`, which is `J0 F (blkOf B)` by part 1 and
`toLin_mem_unitFiltration_zero_compositionChain_iff_red`. His element `ζ` is the matrix with ones
on the superdiagonal and `ϖ` in the lower left corner, which is `iwahoriRotation hϖ m`.

He remarks that `ζ^{n/e}` normalizes `I_{α^e}` when `e` divides `n` and `α` is a composition of
`n/e`, where `α^e` repeats `α` `e` times. Shifting by `n/e` coordinates moves each copy of `α` to
the next one, so `α^e` has the property `IsShiftPeriodic` for `s = n/e` and `t'` the number of
blocks of `α`; part 3 states the remark for every block shape with this property. This module does not construct the repeated shape `α^e` or prove its
periodicity; it proves the hypothesis only for the shape with all blocks of size one. It also does
not formalize his further remarks that `ζ` generates `N_G(I)/I` and that
`⋃_{d ∈ ℤ} ζ^{dn/e} I_{α^e}` is a subgroup with compact image in `PGL(n, F)`, nor the functions
`f^{d,e}_α` defined from these subgroups.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), I 7 (the lattices `L_i` and `L^α_i`, printed p. 854) and
IV 1 (the parahoric subgroup `I_α`, the element `ζ` and the normalization of `I_{α^e}` by
`ζ^{n/e}`, printed p. 862).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.

The lattice chains, their orders, unit groups and normalizers used here are those of the
Library's `Langlands.BushnellKutzko` modules.
