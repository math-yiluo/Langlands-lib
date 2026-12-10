# Continuity of the root characters `ξ_α`

For a linear real reductive group `R`, a Lie subalgebra `𝔥` of `𝔤` and an `ℝ`-linear
functional `α : 𝔥 → ℂ`, `continuous_cartanRootCharacter` proves that the root character

`ξ_α : H → ℂˣ`, `ξ_α(h) = det(Ad(h)|_{𝔤_α})` (`cartanRootCharacter 𝔥 α`, module
`InvariantIntegral`)

is continuous on the Cartan subgroup `H = cartanSubgroup 𝔥`, with its subspace topology from
`⁰G ⊆ G` and the topology of `ℂˣ` as a group of units.

It also proves the two continuity statements behind this:

- `continuous_apply_adjoint`: `g ↦ ψ(Ad(g) A)` is continuous on `G` for every `ℝ`-linear
  `ψ : 𝔤 → ℂ` and every `A ∈ 𝔤`;
- `continuous_apply_complexAdjoint`: `g ↦ φ(Ad(g) X)` is continuous on `G` for every `ℂ`-linear
  `φ : 𝔤_ℂ → ℂ` and every `X ∈ 𝔤_ℂ`.

## Proof

`continuous_apply_adjoint`: `ψ` extends to a real-linear functional `ψ'` on the
finite-dimensional algebra `𝔸` (`LinearMap.exists_extend`), which is continuous for the module
topology of `𝔸`. Since `Ad(g) A = g A g⁻¹` in `𝔸`, the map is `g ↦ ψ'(u(g) A u(g)⁻¹)` with
`u : G → 𝔸ˣ` the embedding of `G` in the units of `𝔸`, and multiplication and inversion of units
are continuous.

`continuous_apply_complexAdjoint`: write `X = 1 ⊗ A + i ⊗ B` with `A, B ∈ 𝔤`
(`exists_eq_one_tmul_add_I_tmul`, module `CartanRootCharacterDuality`). Then
`φ(Ad(g) X) = ψ(Ad(g) A) + i ψ(Ad(g) B)` for the real-linear functional `ψ(C) = φ(1 ⊗ C)` on `𝔤`,
which is continuous by the previous statement.

`continuous_cartanRootCharacter`: fix a basis `b` of the finite-dimensional complex space `𝔤_α`.
Then `ξ_α(h)` is the determinant of the matrix of `Ad(h)|_{𝔤_α}` in `b`
(`LinearMap.det_toMatrix`), and the `(i, j)` entry of that matrix is `φ_i(Ad(h) b_j)`, where
`φ_i` is a `ℂ`-linear extension to `𝔤_ℂ` of the `i`-th coordinate functional of `b`. Each entry is
continuous in `h` by `continuous_apply_complexAdjoint`, so the determinant is continuous
(`Continuous.matrix_det`). A map into `ℂˣ` whose values in `ℂ` depend continuously on `h` is
continuous, since `ℂˣ → ℂ` is an embedding.
