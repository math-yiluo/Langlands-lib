# Induction of a Hilbert representation from a subgroup of index two

Let `H` be a subgroup of index two of a group `G`, let `r ∉ H`, and let `π` be an action
of `H` on a complex inner-product space `E` by bounded operators. The induced
representation `Ind_H^G π` consists of the functions `f : G → E` with
`f (h g) = π h (f g)`. Such a function is determined by its values at `1` and at `r`, since
`G = H ⊔ H r`. This module realizes the induced representation on the Hilbert sum
`Ψ = PiLp 2 (Fin 2 → E)` of two copies of `E` and proves the standard facts about it:
it is a representation, it is unitary when `π` is, it is continuous when `π` is and `H`
is open, and it has an irreducibility criterion of Mackey type. This is the classical
construction of induction from a normal subgroup of finite index, as in Mackey's theory
of induced representations.

## Extension by zero

`subgroupExtendByZero H π g` (written `ε g`) is `π g` for `g ∈ H` and `0` otherwise.

- `subgroupExtendByZero_of_mem`, `subgroupExtendByZero_of_not_mem`,
  `subgroupExtendByZero_one`: the defining cases and `ε 1 = 1`.
- `subgroupExtendByZero_mul_of_mem_left`: `ε a * ε b = ε (a b)` when `a ∈ H`.
- `inner_subgroupExtendByZero`: `ε g` preserves inner products for `g ∈ H` when `π` is
  unitary.
- `subgroupExtendByZero_index_two`: if `H` has index two and `r ∉ H`, then
  `ε u * ε v + ε (u r⁻¹) * ε (r v) = ε (u v)` for all `u, v`. This is the multiplication
  rule of the induced action.

## The induced action

- `indexTwoInducedOperator H π r g` is the operator on `Ψ` with
  `(g x) 0 = ε g (x 0) + ε (g r⁻¹) (x 1)` and
  `(g x) 1 = ε (r g) (x 0) + ε (r g r⁻¹) (x 1)`. Here `x 0` and `x 1` stand for the values
  of an induced function at `1` and at `r`. The lemmas `indexTwoInducedOperator_apply_zero`
  and `indexTwoInducedOperator_apply_one` state these formulas.
- `indexTwoInclusionZero` and `indexTwoInclusionOne` are the inclusions `v ↦ (v, 0)` and
  `v ↦ (0, v)`. `eq_indexTwoInclusionZero_add` writes each `x` as the sum of its two
  parts.
- `indexTwoInducedOperator_one` and `indexTwoInducedOperator_mul` show that the operators
  form a representation. Multiplicativity is `subgroupExtendByZero_index_two` applied to
  each of the four matrix entries.
- `indexTwoInducedAction π hH hr : G →* (Ψ →L[ℂ] Ψ)` is the induced action, and
  `indexTwoInducedAction_apply` unfolds it.
- `indexTwoInducedOperator_of_mem`: for `g ∈ H` the action is diagonal, by `π g` on the
  first copy and by `π (r g r⁻¹)` on the second. `indexTwoInducedOperator_of_not_mem`:
  for `g ∉ H` it exchanges the copies. `indexTwoInducedOperator_inclusionZero` and
  `indexTwoInducedOperator_inclusionOne` restate the diagonal case on the two inclusions.
  `indexTwoInducedOperator_inv_inclusionZero`: `r⁻¹` sends `(v, 0)` to `(0, v)`.
  `indexTwoInducedOperator_self_apply_zero`: the first coordinate of `r x` is `x 1`.

## Unitarity and continuity

- `inner_indexTwoInducedOperator` and `norm_indexTwoInducedOperator`: if `π` preserves
  inner products, so does every operator of the induced action. In both cases (`g ∈ H`
  and `g ∉ H`) each coordinate of `g x` is a single unitary image of one coordinate of
  `x`.
- `isContinuousRepresentation_indexTwoInducedAction`: if `G` is a topological group, `H`
  is open and `(h, v) ↦ π h v` is jointly continuous, then so is `(g, x) ↦ g x`. On
  `H × Ψ` the action is diagonal, by `π h` and `π (r h r⁻¹)`, so it is jointly continuous
  there. Near a point `(g₀, x₀)` the map is `(h, x) ↦ g₀ (h x)` on the open set `g₀ H`,
  a fixed bounded operator composed with the action on `H × Ψ`.

## Irreducibility

- `eq_zero_of_mul_eq_mul_of_eigenvectors`: let `A T₁ = T₂ A` for bounded operators. Let
  `T₁` have a set of eigenvectors with dense span such that no eigenvalue of these
  eigenvectors has a nonzero eigenvector for `T₂`. Then `A = 0`. This lemma is the tool
  for checking the hypothesis of the next theorem with a single group element.
- `isTopologicallyIrreducible_indexTwoInducedAction`: let `E` be complete and `π` be
  unitary and topologically irreducible. Suppose every bounded operator `A` with
  `A π(g) = π(r g r⁻¹) A` for all `g ∈ H` is zero, that is, `π` and its conjugate by `r`
  have no nonzero intertwiner. Then the induced action is topologically irreducible.
  Proof: let `S` be a closed invariant subspace and `P` its orthogonal projection. `P`
  commutes with the unitary operators of the action (`starProjection_commutes_of_map_eq`).
  For `g ∈ H` the action is diagonal, so the off-diagonal blocks of `P` intertwine `π`
  and its conjugate. The block from the first copy to the second is zero by the
  hypothesis. The other block becomes such an intertwiner after multiplication by
  `π (r²)`, so it is zero too. Hence the first coordinate of every vector of `S` lies in
  `S`, and the first coordinates of `S` form a closed `π`-invariant subspace `W` of `E`.
  If `W = 0`, then `S = 0`, because the first coordinate of `r x` is `x 1`. If `W = E`,
  then `S` contains `E × 0`, and its image `0 × E` under `r⁻¹`, so `S = Ψ`.
