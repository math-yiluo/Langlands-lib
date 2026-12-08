# Global symmetric elements of a centralizer in prescribed local congruence classes

Module: `Langlands.Algebra.CentralSimple.SymmetricCentralizerApproximation`.

Let `F` be a number field, `B` a nonzero finite-dimensional `F`-algebra with an involution
`τ`, and `γ ∈ B`. Write `F_v` for the completion `Langlands.Global.placeCompletion F v` at a
place `v`.

- `exists_place_coord_symmetricCentralizer_congruent`: the box statement
  `exists_isOpen_coord_symmetricCentralizer_congruent` of
  `Langlands.Algebra.CentralSimple.SymmetricCentralizerCongruence` holds at every place `v`
  of `F`, with `k = F_v`.
- `exists_symmetricCentralizer_approx`: let `S` be a finite set of finite places, and let
  `m_v`, for every place `v`, be a `τ_v`-symmetric unit of `F_v ⊗[F] B` commuting with
  `1 ⊗ γ`. Then there is a nonzero `s ∈ symmetricCentralizer τ γ` such that, at every
  infinite place and at every place of `S`, if `1 ⊗ s` is a unit then
  `1 ⊗ s = t m_v τ_v(t)` for a unit `t` of `F_v ⊗[F] B` commuting with `1 ⊗ γ`.

## Proofs

For an infinite place `w` the completion `w.Completion` is given the nontrivially normed
field structure of its normed field structure, with `‖2‖ = 2` through the isometric
embedding into `ℂ`; for a finite place it is `Valued.toNontriviallyNormedField`. Both
completions have characteristic zero, so `2 ≠ 0`, and the box statement applies.

For `exists_symmetricCentralizer_approx`, fix a basis `e` of `symmetricCentralizer τ γ` and
take the boxes `W_v` of the first result at the infinite places and the places of `S`. For
each coordinate `j`, weak approximation at the finite places in `S` together with all
infinite places (`Langlands.Global.AdelicFunctoriality.exists_algebraMap_mem_open`) gives
`x_j ∈ F` with image in `W_v j` at each of these places. Put `s = ∑ⱼ x_j eⱼ`; then
`symmetricCentralizerCoord` of the images of `x` is `1 ⊗ s`
(`symmetricCentralizerCoord_algebraMap`), and the box statement gives the local
congruences. At one infinite place the coordinate vector is nonzero, so `x ≠ 0`, and
`s ≠ 0` because `e` is linearly independent.
