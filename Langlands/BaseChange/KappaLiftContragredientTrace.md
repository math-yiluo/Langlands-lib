# The transposed `κ`-intertwiner and its twisted character

This module is the representation-theoretic half of Henniart–Herb, *Automorphic induction for
`GL(n)` (over local non-archimedean fields)* (1995), 4.5, Proposition (c) (printed p. 149):
from a `κ`-intertwiner `A` of a smooth representation `π` of `GL_n(F)` (`IsKappaIntertwiner`,
module `Langlands.BaseChange.KappaLift`) it builds a `κ`-intertwiner of the smooth
contragredient `π̌` and computes its twisted character. Here `F` is a nonarchimedean local
field and `κ : Fˣ →* Circle`.

## Declarations

- `IsKappaIntertwiner.apply_comm`: the intertwining identity `π(g)(A v) = κ(det g) · A(π(g) v)`
  read at a vector.
- `IsKappaIntertwiner.exists_openSubgroup`: if `π` is smooth, `κ ∘ det` is trivial on an open
  subgroup `K`. Take `v` with `A v ≠ 0` and `K` fixing both `v` and `A v`; for `k ∈ K` the
  identity gives `A v = κ(det k) · A v`, so `κ(det k) = 1`.
- `IsKappaIntertwiner.dualMap_mem_smoothVectors`: for a smooth functional `ℓ`, `ℓ ∘ A` is
  smooth. If `ℓ` is fixed by the open subgroup `K` then `ℓ ∘ A` is fixed by `K ∩ K₀`, where
  `κ ∘ det` is trivial on `K₀`.
- `kappaTranspose hπ hA : Module.End ℂ (SmoothDual π)`, the map `ℓ ↦ ℓ ∘ A` on the smooth dual
  (`kappaTranspose_apply`: `(kappaTranspose hπ hA ℓ) v = ℓ (A v)`).
- `IsKappaIntertwiner.kappaTranspose`: `kappaTranspose hπ hA` is a `κ`-intertwiner of
  `smoothContragredient π`. It is nonzero because, for `v` with `A v ≠ 0`, some smooth
  functional does not vanish at `A v` (`CompactSplitting.exists_smooth_functional_ne_zero`,
  using that the compact open subgroups of `GL_n(F)` are cofinal,
  `LevelZero.compactOpen_cofinal`). The intertwining identity follows from that of `A` at
  `g⁻¹` and `κ(det g) κ(det g⁻¹) = 1`.
- `twistedDistribution_kappaTranspose`: for a left Haar measure `μ` on `GL_n(F)` that is
  invariant under inversion, an admissible `π` with admissible `π̌`, and a Schwartz–Bruhat
  function `φ`,

  `tr(π̌(φ) ∘ A') = tr(π(φ(·⁻¹)) ∘ A)`, with `A' = kappaTranspose hπ hA`

  (`twistedDistribution μ (smoothContragredient π) hdual A' φ =
  twistedDistribution μ π hπa A (Hecke.TestFunction.inversion φ)`).

## Proof of the trace identity

The operator `π̌(φ) ∘ A'` on the smooth dual is the transpose of `A ∘ π(φ(·⁻¹))` restricted to
the smooth dual. Both send `ℓ` to `v ↦ ℓ(A(π(φ(·⁻¹)) v))` by
`Hecke.integratedAction_smoothDualPairing`, which uses finiteness of `μ` on compact sets
and invariance under inversion. Left invariance and inversion invariance give right
invariance, which `Character.integratedAction_dualMap_range_le_smoothVectors` uses to
place the full algebraic transpose image of `π(φ(·⁻¹))` in the smooth dual. The
transpose of `A ∘ π(φ(·⁻¹))` also has image in the smooth dual because it factors
through this transpose. So
`FiniteRankEnd.trace_transposeOn` gives `tr(π̌(φ) ∘ A') = tr(A ∘ π(φ(·⁻¹)))`, and the trace
cyclicity `FiniteRankEnd.trace_comp_of_hasNoetherianRange` turns this into
`tr(π(φ(·⁻¹)) ∘ A)`. The argument follows the proof of
`Character.distribution_smoothContragredient`, the case `A = 1`.
