# Transitions between block models of a multipliable root

Module `Langlands.BruhatTits.IntegralModels.MultipliableRootBlockTransitions`. All
declarations are at an arbitrary universe `u`, in namespace
`Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified field
with valuation ring `O = (MaximalUnramified.valuation F).valuationSubring`, `G` an affine group
over `K` with building data `B`, and `a` a relative root. `P : ValuedUnitaryRootGroupCoordinates
B a` are valued unitary coordinates `R_{E/K} U_{L/E} → U_a ⊆ G`, and `y` is a point of the
apartment. `P.blockModel y r` (module `MultipliableRootBlockModels`) is the restricted unitary
lattice model `R_{O_E/O} X_{r',s'}` (`canonicalWeilLatticeModel`) with
`r' = P.latticeDepth y r` and `s' = 2 P.latticeDepth y (r/2)`. The depths `r`, `s` of the
statements below are real numbers.

## Statements

- `blockModel_isSmooth P y r`: `P.blockModel y r` is smooth. This is
  `canonicalWeilLatticeModel_isSmooth` at the two lattice depths.
- `blockModel_depths_le P y hrs`: for `r ≤ s`, both lattice depths of the block model at `r`
  are at most those at `s`: `P.latticeDepth y r ≤ P.latticeDepth y s` and
  `2 P.latticeDepth y (r/2) ≤ 2 P.latticeDepth y (s/2)`. Both follow from monotonicity of
  `P.latticeDepth y` (`latticeDepth_mono`).
- `exists_blockModel_transition P y hrs`: for `r ≤ s` there is a homomorphism
  `ψ : P.blockModel y s → P.blockModel y r` extending the identity of the generic group whose
  special-fibre kernel is smooth, connected and unipotent. The homomorphism is
  `canonicalWeilLatticeTransition` for the ordered depths of `blockModel_depths_le`, and the
  kernel properties are `canonicalWeilLatticeModel_kernel_properties`.

The statements are phrased through `blockModel` so that later modules can use the
transition between block models without unfolding `blockModel` to the lattice model.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Lemma C.5.3 (printed p. 705,
PDF p. 736): for depths `r ≤ s` the natural map between the special fibres of the models
`𝒰_{a,x,s}` and `𝒰_{a,x,r}` of a root group has smooth, connected, unipotent kernel. In the
proof of Proposition C.5.1 (printed pp. 703–704) the models of a multipliable root group are
restrictions of scalars of the models `X_{r,s}` of KP §C.4, and Lemma C.4.4 (printed p. 701)
states that for `r₁ ≤ r₂` and `s₁ ≤ s₂` the map between the special fibres of `X_{r₂,s₂}` and
`X_{r₁,s₁}` has smooth, connected, unipotent kernel. The Library's
`canonicalWeilLatticeModel_kernel_properties` (module `SU3RootUnitaryCanonicalWeilModel`) is
its form of Lemma C.4.4 combined with Weil restriction. This module applies it to the lattice
depths of the block models.
