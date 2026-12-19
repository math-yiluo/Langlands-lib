# Cyclic cocycles in groups with a divisible abelian filtration

Module `Langlands.GroupTheory.FilteredCyclicCocycle` proves a vanishing statement for the
first cohomology of a finite cyclic group acting on a group with a finite filtration whose
graded pieces are uniquely divisible by the order of the group. It is the group-theoretic
step in the standard proof that `H¹(⟨σ⟩, U) = 1` for a unipotent group `U` with an
automorphism `σ` of order `m` invertible on the coefficients: filter `U` by subgroups whose
successive quotients are vector groups, on which multiplication by `m` is bijective, and
remove the cocycle one graded piece at a time (the usual dévissage for cohomology of
unipotent groups).

## Setting

`P` is a group, `σ : P →* P` an endomorphism with `σ^[m] = id`, so that `σ` generates an
action of a cyclic group of order dividing `m`. A cochain is an element `a : P`; its partial
products are

- `partialProd σ a j = a · σ(a) ⋯ σ^{j-1}(a)` (with `partialProd σ a 0 = 1`),

and `a` is a cocycle when `partialProd σ a m = 1`. A coboundary is an element of the form
`b⁻¹ σ(b)`.

## Declarations

- `partialProd`, `partialProd_zero`, `partialProd_succ`: the partial products above.
- `iterate_map_mul'`, `iterate_map_inv'`: iterates of a group homomorphism are
  multiplicative and commute with inversion.
- `mul_map_partialProd`: `a · σ(p_j) = p_{j+1}` where `p_j = partialProd σ a j`.
- `partialProd_twist`: the partial products of the twisted cochain `v⁻¹ a σ(v)` are
  `v⁻¹ p_j σ^j(v)`. In particular, if `σ^[m] = id` and `a` is a cocycle, so is every twist
  `v⁻¹ a σ(v)`.
- `partialProd_mem`: if `a` lies in a `σ`-stable subgroup `S`, so do all `p_j`.
- `partialProd_inv_mul_map`: the partial products of a coboundary `v⁻¹ σ(v)` are
  `v⁻¹ σ^j(v)`; with `σ^[m] = id`, every coboundary is a cocycle.
- `map_partialProd`: a homomorphism `ι : P →* Q` with `ι ∘ σ = τ ∘ ι` sends the partial
  products for `σ` to those for `τ`: `ι (partialProd σ a j) = partialProd τ (ι a) j`.
- `prodPartial σ a j = p_0 p_1 ⋯ p_{j-1}`: the product of the first `j` partial products.
- `map_one_of_additive`, `map_inv_of_additive`, `map_pow_of_additive`: a map `q : P → W` to
  an additive commutative group that is additive on a subgroup `S`
  (`q (x y) = q x + q y` for `x, y ∈ S`) sends `1` to `0`, `x⁻¹` to `-q x` and `x^n` to
  `n • q x` on `S`.
- `exists_twist_mem_next`: one step of the dévissage. Let `S' ≤ S` be `σ`-stable subgroups
  (the inclusion is not assumed; only the stated hypotheses are used), and `q : P → W`
  additive on `S`, with `q x = 0 ↔ x ∈ S'` for `x ∈ S`, every value `q x` (`x ∈ S`) of the
  form `m • q y` with `y ∈ S`, and `W` without `m`-torsion. Then for every cocycle `a ∈ S`
  there is `v ∈ S` with `v⁻¹ a σ(v) ∈ S'`.
- `exists_eq_inv_mul_map` (main result): let `S : ℕ → Subgroup P` be decreasing and
  `σ`-stable with `S N = ⊥`, and let `q k : P → W k` be additive on `S k`, with kernel
  `S (k + 1)` on `S k`, values divisible by `m` inside `S k`, and `W k` without `m`-torsion.
  Then every cocycle `a ∈ S k` (`partialProd σ a m = 1`) equals `b⁻¹ σ(b)` for some
  `b ∈ S k`.

## Proof

For `exists_twist_mem_next`, put `y = prodPartial σ a m = p_0 ⋯ p_{m-1} ∈ S`. Additivity of
`q` on `S` gives `q y = ∑_{i<m} q p_i` and `q (σ y) = ∑_{i<m} q (σ p_i)`; by
`mul_map_partialProd`, `q (σ p_i) = q p_{i+1} − q a`, and the cocycle condition
`p_m = 1 = p_0` turns the shifted sum back into `q y`, so `q (σ y) = q y − m • q a`.
Choose `v ∈ S` with `m • q v = q y`. Then `(v^m)⁻¹ y` has `q`-value `0`, so it lies in `S'`,
hence so does its image under `σ`, and therefore `q (σ (v^m)) = q (σ y)`, that is
`m • q (σ v) = q y − m • q a`. Consequently
`m • q (v⁻¹ a σ v) = −q y + m • q a + q y − m • q a = 0`; since `W` has no `m`-torsion,
`q (v⁻¹ a σ v) = 0`, i.e. `v⁻¹ a σ(v) ∈ S'`.

For `exists_eq_inv_mul_map`, induct on the distance `j` from `k` to `N`. If `N ≤ k`, then
`a ∈ S k ≤ S N = ⊥`, so `a = 1 = 1⁻¹ σ(1)`. Otherwise `exists_twist_mem_next` gives `v ∈ S k`
with `a' = v⁻¹ a σ(v) ∈ S (k + 1)`; `a'` is again a cocycle by `partialProd_twist` and
`σ^[m] = id`, so by induction `a' = b'⁻¹ σ(b')` with `b' ∈ S (k + 1)`, and then
`a = (b' v⁻¹)⁻¹ σ(b' v⁻¹)` with `b' v⁻¹ ∈ S k`.
