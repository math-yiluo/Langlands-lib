# Partitions of unity of module sheaves and lifting of global sections

This module develops the part of the theory of fine sheaves needed for acyclicity. Let `X` be a
topological space and `R` a commutative ring.

- `res F h` restricts sections of a module sheaf `F` to a smaller open set. `res_res`, `res_add`,
  `res_sub` and `res_naturality` are its basic properties, and `evalAt`, `sum_app_apply`,
  `sub_app_apply` and `add_app_apply` evaluate sums and differences of sheaf morphisms on
  sections.
- `VanishesOn η W`: the morphism `η` kills every section over every open subset of `W`. It is
  stable under restriction to smaller opens, sums and differences.
- `PartitionOfUnity F U`, for a family `U : X → Opens X` of open sets indexed by the points of
  `X`, is a family of endomorphisms `η i` of `F` with two properties. Support: each `η i`
  vanishes on every open set disjoint from some closed set `C ⊆ U i`. Local finiteness: every
  point has an open neighborhood `W` and a finite set `S` of indices such that `η i` vanishes
  on `W` for `i ∉ S` and `∑_{i ∈ S} η i - 𝟙` vanishes on `W`. This is a partition of unity of
  `F` subordinate to `U` in the sense of fine sheaves, written with endomorphisms.
- `HasPartitions F`: `F` has such a partition for every locally finite open cover indexed by
  the points.

## Lifting

`surjective_global_of_hasPartitions` states the following. On a paracompact space, for a short
exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of module sheaves whose first term has partitions of
unity, every global section of `F₃` lifts to a global section of `F₂`. The proof:

1. Local lifts `t_x` of the global section `s` on open neighborhoods `U_x` of the points exist
   because `F₂ ⟶ F₃` is locally surjective. Paracompactness gives a locally finite precise
   refinement `V_x ⊆ U_x` (Mathlib's `precise_refinement`) and lifts `τ_x` on `V_x`.
2. Take a partition `η` of `F₁` subordinate to `V`. The differences of two lifts on a common open
   set lie in `F₁` (`LiftData.diff`, from left exactness of sections).
3. Around each point `z`, choose an open set `W_z` and a finite set `T_z` of indices. They are
   chosen so that `W_z ⊆ V_j` for `j ∈ T_z`, each `η j` with `j ∉ T_z` vanishes on `W_z`, and
   `∑_{j ∈ T_z} η j` is the identity on `W_z`. The open set `W_z` intersects the neighborhood
   given by local finiteness with `V_j` for the indices whose `V_j` contains `z` and with the
   complements of the supports of the others.
4. On `W_z` put `w_z = τ_l + f(∑_{j ∈ T_z} η_j(τ_j - τ_l))` (`LiftData.val`), with `z ∈ V_l`.
   These sections are compatible on overlaps. The value does not depend on the base index `l`
   when `∑ η_j` is the identity (`LiftData.val_eq`), and adding indices whose `η_j` vanish does
   not change it (`LiftData.val_union`). They glue to a global section of `F₂`, which maps to
   `s` because every `w_z` maps to the restriction of `s` (`LiftData.g_val`).

This is the classical argument by which fine sheaves are shown to be soft and acyclic on
paracompact spaces, carried out directly for lifts of global sections.
