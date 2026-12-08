# Induction in stages for archimedean block induction: algebra of induced maps

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, proves
algebraic properties of the induced maps `stageMap C z L` of `StageInduction.lean`:
slices, compositions, injectivity, and membership in block inductions when the source or the
target is a block induction of the coarse shape `C` itself. `F = ℝ` or `ℂ` (any `RCLike` field)
and `K = unitaryCompact F N`.

Notation: `C` is a block shape of `N` with block Levi `M_C`, `χ = inducingCharacter C z`,
`m_q = C.leviProjection F q` for `q` in the standard parabolic of `C`, and
`IsSliceEquivariant C z L f` is the hypothesis of `StageInduction.lean` that `L` commutes with
right translation by compact Levi elements on the slices of `f` at unitary points.

## Slices and compositions

- `slice_stageMap_of_compact`: for `κ ∈ K`, `slice C z (stageMap C z L f) κ = L (slice C z f κ)`,
  from `stageMap_apply` at `q = m ∈ M_C`.
- `slice_stageMap`: the slice at `q κ` is `χ(m_q)` times the right translate by `m_q` of
  `L (slice C z f κ)`.
- `stageMap_comp`: `stageMap C z L' (stageMap C z L f) = stageMap C z (L' ∘ L) f`. Both sides are
  computed with the chosen factorization `g = q κ`, and the slice of the inner induced map at
  `κ` is `L (slice C z f κ)`.
- `stageMap_unipotent_coarse`: the induced map is left invariant under the unipotent radical of
  `C`: for `u` in the radical, `u q` has the same Levi component as `q`.

## Injectivity

- `exists_tensorMap_leftInverse`: if every `T_j` is injective on `Z_j`, then `⊗_j T_j` has a left
  inverse `⊗_j S_j` on the span of products of the `Z_j` (`RealLeviProducts.prodSpan Z`): take
  left inverses of the restrictions (`LinearMap.exists_leftInverse_of_injective`) and use
  `StageTensor.tensorMap_comp` and `StageTensor.tensorMap_congr`.
- `eq_zero_of_stageMap_eq_zero`: if `f` is left invariant under the unipotent radical of `C`,
  `L` is injective on the slices of `f` at unitary points, and `stageMap C z L f = 0`, then
  `f = 0`. The slices of the induced map at unitary points vanish, so the slices of `f` do, and
  `f(q κ) = χ(m_q) · slice C z f κ (m_q)` (`apply_parabolic_mul_of_unipotent`).

## Coarse sources and coarse targets

- `stageMap_coarse_mem_inducedKFinite`: for blocks `J` of `C`, a refinement `D` with blocks `ρ`,
  and maps `T_i` sending the `K`-finite functions of `J_i` into `I_{D_i}(ρ_i, s|_i - t_i)`,
  compatibly with unitary right translations and right derivatives, `stageMap C t (⊗_i T_i)`
  sends `K`-finite functions of `I(J, t)` to `K`-finite functions of `I_{C.flatten D}(ρ, s)`.
  This is `stageMap_mem_inducedKFinite` (`StageMembership.lean`) for `V = I(J, t)`; the slices
  of `K`-finite functions of `I(J, t)` at unitary points lie in the span of products of the
  `K`-finite functions of the blocks by `slice_mem_kFiniteLeviProduct` (module `SliceKFinite`).
- `stageMap_mem_inducedKFinite_coarse`: with `V` and `Z_i` as in `stageMap_mem_inducedKFinite`
  and maps `T_i` sending `Z_i` into the spaces of blocks `J_i` of `C`, compatibly with unitary
  right translations and right derivatives, `stageMap C z (⊗_i T_i)` sends the `K`-finite
  functions of `V` into `I(J, z)`. The proof follows `stageMap_mem_inducedKFinite`: iterated
  right derivatives commute with the induced map (`rightDerivative_stageMap_tensorMap`), and the
  covariance along `C` comes from `stageMap_unipotent_coarse` and `slice_stageMap`, since the
  spaces of the blocks are stable under right translation.

This is internal infrastructure for induction in stages, a standard property of parabolic
induction used throughout Moeglin–Waldspurger (1989), Chapter I.
