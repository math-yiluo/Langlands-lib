# Local two-block radicals inside the adelic lifted radicals

Let `v` be a finite place of a number field `K`. This module shows that the lifted unipotent
radical of a two-block parabolic subgroup in the local cover of `GL_{r+1}(K_v)` maps into the
lifted adelic radical of the same shape. The map is the inclusion of the local cover into the
adelic cover. A lifted local element over the block matrix `[[1, C], [0, 1]]` goes to the lift of
the adelic block matrix supported at `v` with component `C`. The lifts are unique because the
kernel of each cover is central and killed by `n`, and `n` is invertible in `K_v`.

This compatibility is implicit in the proof of Theorem II.2.5(a) of Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHÉS 59, 1984). On p. 123 they show that the last layer of the
mirabolic filtration of the local representation has zero Jacquet quotients along the lifted
radicals contained in the mirabolic subgroup. On p. 125 they use this vanishing in the Fourier
expansion of the restriction of an automorphic form to the lifted mirabolic subgroup. This module
identifies the embedded local lifts with the single-place elements of the adelic lifts. Through an
equivariant realization of the local representation, the local Jacquet vanishing then applies to
the corresponding constant-term evaluations on the mirabolic subgroup. The Lean statements and
proofs are this module's own; all results are proved.

## Two-block radicals of `GL_N`

`ProductLeviChamber.twoBlock N m hm hmN` is the block shape `(m, N - m)`. Let `m + b = N`, and let
`blockUnipotent hmb C` be the matrix `[[1, C], [0, 1]]` for `C` an `m × b` matrix over a
commutative ring `R`.

- `ProductLeviChamber.blockUnipotent_mem_unipotentSubgroup_twoBlock`: `blockUnipotent hmb C`
  lies in the unipotent radical `(twoBlock N m hm hmN).unipotentSubgroup R`.
- `ProductLeviChamber.exists_blockUnipotent_eq_of_mem_unipotentSubgroup_twoBlock`: every element
  of that radical is `blockUnipotent hmb C` for some `C`.

The proofs compare the block indices of the shape with the coordinates
`Fin m ⊕ Fin b ≃ Fin N` of `blockUnipotent` (from `twoBlock_index_val`). They then use the
description of the radical by `mem_unipotentSubgroup_iff` and `mem_parabolic_iff`: zero below
the diagonal blocks, identity on them.

## Uniqueness of lifts

`matrix_monoidHom_ext_of_map_eq`. Let `F` be a field with `(n : F) ≠ 0`, and let `q : E →* G` have
central kernel killed by `n`. Two homomorphisms `α`, `β` from the additive group of `a × b`
matrices over `F` to `E` with `q ∘ α = q ∘ β` are equal. Write `C = n • (n⁻¹ C)`. Then `α C` and
`β C` are the `n`-th powers of `α (n⁻¹ C)` and `β (n⁻¹ C)`, and these have the same image under
`q`. Equal images give equal `n`-th powers (`pow_eq_of_map_eq_of_central_kernel`).

## The adelic cover

Let `n` be positive (`[NeZero n]`), and let `D` be adelic cover data of `GL_r` over `K` with the
tame levels, with coefficients killed by `n` (`hA`).

- `blockUpperUnipotentHom hab`: `C ↦ blockUnipotent hab C` as a homomorphism into the upper
  unitriangular group.
- `localEmbedding_eq_of_projection_eq_blockUnipotent`. Let `t` be a homomorphism from the
  `a × b` matrices over `K_v` to the local cover at `v` with `t C` over `blockUnipotent hab C`. Let
  `L` be a lift of the adelic block radical (`IsUnipotentLift`). Then `D.localEmbedding v (t C)`
  equals `L` of the adele matrix `C.map (kpAdeleSingle v)`. By the uniqueness above, `t` equals
  the canonical local lift `kpLocalUpperUnipotentLift` composed with
  `blockUpperUnipotentHom`. For that lift the statement is
  `localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent`. `K_v` has characteristic zero
  and `n` is positive, so `(n : K_v) ≠ 0`.

## The local cover

Let `F` be a non-archimedean local field and `σ` a central extension of `GL_{r+1}(F)` by `μ_n(F)`
with `(n : F) ≠ 0`. Let `0 < m < r + 1` and `m + b = r + 1`.

- `kpTwoBlockRadicalLift σ hn hm hmr hmb`: `C ↦` the canonical section `kpRadicalSection` over
  the radical of `twoBlock (r + 1) m`, applied to `blockUnipotent hmb C`. It is a homomorphism.
- `projection_kpTwoBlockRadicalLift`: it lies over `blockUnipotent hmb C`.
- `exists_kpTwoBlockRadicalLift_eq`: take any local splitting data `D` for the topology. Every
  element of the lifted radical `(kpParabolicTriple σ D hn (twoBlock (r + 1) m hm hmr)).U` is
  `kpTwoBlockRadicalLift` of some `C`. That radical is the range of `kpRadicalSection`, so this
  is the surjectivity statement for the linear radical.

## The finite-place realization

Take the Kazhdan–Patterson adelic cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` of
`GL_{r+1}`, and its local cover at the finite place `v`,
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle`. The inclusion of the local cover is
`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`.

- `kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift`: the inclusion sends
  `kpTwoBlockRadicalLift … C` to `L` of `C.map (kpAdeleSingle (.inl v))`, for every lift `L` of
  the adelic block radical of shape `(m, b)`. The equivalence `kpFinitePlaceCoverEquiv` lies over
  the identity of the linear group (`kpFinitePlaceCoverEquiv_right`). So the composite with
  `kpTwoBlockRadicalLift` lies over `blockUnipotent`, and the adelic result applies.
- `exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpParabolicTriple_U`: for any local splitting
  data `Dv`, the inclusion sends every element of the lifted radical of
  `twoBlock (r + 1) m hm hmr` to `L (ofAdd Y)` for some adele matrix `Y`.
