# Block gradings of a lattice chain and the levels of block endomorphisms

The module `Langlands.BushnellKutzko.BlockLevelCalculus` develops a calculus of "levels" for
the blocks of endomorphisms with respect to a lattice chain that is split into blocks by
idempotents. Its main result, `BlockGrading.mul_swap_subset`, is a Tits-system step
`H v H s H ⊆ H v s H` for `H = (D ∩ U(𝔄)) U¹(𝔄)` and monomial elements `v` and `s` whose
inverses are monomial for the inverse permutations, when the affine permutation of `v`
ascends at the adjacent exchange of `s`.

## Mathematical context

In BK93 (5.6.12)–(5.6.14) (Bushnell–Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, 1993, printed pp. 192–193) the support of the Hecke operators of a simple type
is controlled by the property `w U s ⊆ U w s U` (5.6.13) of the parahoric `U = U(𝔅)` of
`B_β^×` and an element `w` with `ℓ(ws) = ℓ(w) + ℓ(s)`. BK93 derives it from the Tits system
of an Iwahori subgroup and a comparison of length functions (5.6.14). This module proves an
analogous inclusion directly, for the group `H = (D ∩ U(𝔄)) U¹(𝔄)` attached to a chain `𝓛`
of `O`-lattices in the `K`-vector space `V` (`LatticeChain O K V`) with a block grading. It
uses no lengths: it decomposes `U¹(𝔄)` into a root
subgroup and the part that `s` conjugates into `U¹(𝔄)`. The hypothesis on `v` is the ascent
`u i < u (i + 1)` of the affine permutation `u` for which `v` is monomial, as produced by
`AffinePerm.exists_ascending_word`.

Notation: for a lattice chain `𝓛` with lattices `L_s`, `𝓛.endFiltration d` is
`𝔓^d = {x : x L_s ⊆ L_{s+d} for all s}`, `𝓛.order = 𝔄 = 𝔓^0`, and `𝓛.unitFiltration n` is
`U^n(𝔄)` (so `U⁰(𝔄) = U(𝔄) = 𝔄^×`).

## Definitions

- `BlockGrading 𝓛 e`: endomorphisms `ε t` (`t : ℤ`) of `V`, periodic of period `e`, that are
  idempotent, mutually orthogonal for `t ≢ s (mod e)`, sum to `1` over `t = 0, …, e − 1`,
  preserve every `L_s`, and satisfy the jump condition `ε_t L_s ⊆ L_{s+1}` for
  `s ≢ t (mod e)`. So the block of index `t` only drops at the levels `≡ t (mod e)`.
- `BlockGrading.IsLev g a b x`: `x` maps the block of `a` to the block of `b`
  (`ε_b x = x = x ε_a`) and maps `L_{a + e c}` into `L_{b + e c}` for every `c`.
- `BlockGrading.IsMonomial g u w` for `u : Equiv.Perm ℤ` and a unit `w`:
  `w ε_t = ε_{u t} w` and `w (ε_t L_t) ⊆ L_{u t}` for every `t`. The condition is one-sided:
  it says nothing about `w⁻¹`, and the statements below that need `w⁻¹` to be monomial for
  `u⁻¹` assume it separately. The separate hypothesis is needed. Over a nonarchimedean local
  field with integers `𝔬` and uniformizer `π`, take `V` with basis `e₀, e₁`, the chain
  `L₀ = 𝔬 e₀ + 𝔬 e₁`, `L₁ = π𝔬 e₀ + 𝔬 e₁`, `L_{t+2} = π L_t`, and the grading of period `2`
  with `ε_0`, `ε_1` the coordinate projections onto the lines of `e₀` and of `e₁`. The
  automorphism `s` with `s e₀ = e₁`, `s e₁ = π² e₀` is monomial for the adjacent exchange at
  `0`, but `s⁻¹` is not. The map `y` with `y e₀ = 0`, `y e₁ = π e₀` has level `1 → 2`, while
  `s⁻¹ y s` sends `e₀` to `π⁻¹ e₁` and so does not preserve `L₀`: the conclusion of
  `conj_swap_mem` below fails without its hypothesis on `s⁻¹`.
- `LatticeChain.unitProduct 𝓛 D`, for a subgroup `D` of `Aut_K(V)`: the subgroup of products
  `u k` with `u ∈ D ∩ U(𝔄)` and `k ∈ U¹(𝔄)` (`mem_unitProduct`, `mem_unitProduct_of_mem`,
  `unitFiltration_one_le_unitProduct`).

## Statements

Block gradings (namespace `BlockGrading`):

- `eps_add_mul`, `eps_congr`, `eps_apply_eps`: `ε_{t + e q} = ε_t`, `ε_s = ε_t` when
  `e ∣ s − t`, and `ε_t (ε_t v) = ε_t v`.
- `eps_mem_of_forall`: for `n : ℕ` and `v ∈ L_s`, if no `r` with `s ≤ r < s + n` satisfies
  `e ∣ r − t`, then `ε_t v ∈ L_{s+n}`.
- `eps_mem_emod`: for `0 < e` and `v ∈ L_s`, `ε_t v ∈ L_{s + ((t − s) mod e)}`, the first
  level `≥ s` congruent to `t`.
- `IsLev.mem_endFiltration`: for `0 < e`, an `x` with `IsLev a b x` lies in `𝔓^{b−a}`.
  `IsLev.mem_one`: for `0 < e` and `a < b`, such an `x` lies in `𝔓 = 𝔓^1`.
- `isLev_of_mem_endFiltration`: for `0 < e`, `x ∈ 𝔓^d` and all `a, b`, the block
  `ε_b x ε_a` has `IsLev a (a + d + ((b − (a + d)) mod e))`.
- `IsLev.mul`: `IsLev a b x` and `IsLev b c y` give `IsLev a c (y x)`. `IsLev.neg`:
  `IsLev a b x` gives `IsLev a b (−x)`. `IsLev.shift`: `IsLev a b x` gives
  `IsLev (a + e q) (b + e q) x`. `IsLev.mono`: `IsLev a b x`, `b' ≤ b` and `e ∣ b − b'` give
  `IsLev a b' x`. The congruence is needed because the target block changes with the target
  level: in the period-two example given with `IsMonomial` above, `ε_0` has level `0 → 0`, but not level `0 → −1`,
  since `ε_{−1} ε_0 = ε_1 ε_0 = 0`.
- `IsLev.conj`: if `IsLev a b x`, `u` is affine of period `e`, `w` is monomial for `u` and
  `w⁻¹` for `u⁻¹`, then `IsLev (u a) (u b) (w x w⁻¹)`.
- `conj_mem_unitFiltration_one`: let `0 < e`. If `x − 1` has level `i → i + 1`, `u` is
  affine of period `e` with `u i < u (i + 1)`, `v` is monomial for `u` and `v⁻¹` is monomial
  for `u⁻¹`, then `v x v⁻¹ ∈ U¹(𝔄)`.
- `conj_swap_mem`, `conj_swap_mem_order`: let `2 ≤ e`, let `s` be monomial for the adjacent
  exchange `adjSwap e i` and `s⁻¹` monomial for its inverse (which is `adjSwap e i` again,
  `adjSwap_inv`). Then `s⁻¹ y s ∈ 𝔓` for every `y` of level `a → b` with `a < b` other than
  the block `i → i + 1` (`a ≡ i (mod e)`, `b = a + 1`), and `s⁻¹ y s ∈ 𝔄` for every `y ∈ 𝔄`
  that commutes with all `ε_t`.
- `exists_swap_decomposition` (**root decomposition**): let `2 ≤ e`, let `s` be monomial for
  `adjSwap e i` and `s⁻¹` monomial for its inverse. Every `k ∈ U¹(𝔄)` is `k = x k'` with
  `x − 1` of level `i → i + 1`, `k' ∈ U¹(𝔄)` and `s⁻¹ k' s ∈ U¹(𝔄)`.
- `diag_comm`: for `0 < e` and every endomorphism `y` of `V`, the block-diagonal part
  `∑_{r=0}^{e−1} ε_r y ε_r` commutes with every `ε_t`.
- `exists_diagonal` (**diagonal part**): for `0 < e` and `u ∈ U(𝔄)` there is a unit
  `μ ∈ U(𝔄)` whose underlying endomorphism is the block-diagonal part
  `δ(u) = ∑_{t=0}^{e−1} ε_t u ε_t`, with `μ⁻¹ u ∈ U¹(𝔄)`.
- `mul_swap_subset` (**step along an ascent**): let `2 ≤ e`, let `D` be a subgroup that
  contains, for each of its elements `c`, every unit whose underlying endomorphism is the
  block-diagonal part `∑_{t=0}^{e−1} ε_t c ε_t` (hypothesis `hD`), and let
  `H = unitProduct 𝓛 D`. If `s ∈ D` is monomial for `adjSwap e i` (and `s⁻¹` for its inverse),
  and `v` is monomial for an affine permutation `u` of period `e` (and `v⁻¹` for `u⁻¹`) with
  `u i < u (i + 1)`, then `H v H s H ⊆ H (v s) H`.
- `adjSwap_inv`: the adjacent exchange is an involution. `not_dvd_sub_of_lt`: distinct
  `r, t < e` are not congruent modulo `e`.
- `IsMonomial.le_apply`, `IsMonomial.le_apply_iff`: if the levels are nondegenerate
  (`ε_t L_t ⊄ L_{t+1}` for all `t`), `w⁻¹` is monomial for `u⁻¹` and `w` maps `L_t` into
  itself, then `t ≤ s` implies `t ≤ u s`; if moreover `w` is monomial for `u` and `w⁻¹` also
  maps `L_t` into itself, then `t ≤ u s ↔ t ≤ s` for all `s`.

Lattice chains (namespace `LatticeChain`):

- `mem_unitFiltration_of_sub_mem`: a unit `w` with `w − 1 ∈ 𝔓^n`, `n ≥ 1`, lies in `U^n(𝔄)`.
- `conj_mem_unitFiltration_of_mem`: `U(𝔄)` normalizes `U^n(𝔄)`.

## Proof

`eps_mem_of_forall` is an induction on the number of levels passed, using the jump condition
at each level not congruent to `t`. `IsLev.mem_endFiltration` applies `eps_mem_emod` to move
`ε_a L_s` to a level `≡ a` and then uses `maps`. `IsLev.conj` follows from the commutation
rules of `w` and `w⁻¹` with the idempotents and the periodicity `u (t + e c) = u t + e c`.

`exists_swap_decomposition`: let `p = k − 1 ∈ 𝔓` and `n = ε_{i+1} p ε_i`, of level
`i → i + 1`. Since `ε_i ε_{i+1} = 0`, `n² = 0`, so `x = 1 + n` is a unit with inverse
`1 − n`. Put `k' = x⁻¹ k`; then `k' − 1 = p − n − n p`. Decompose `k' − 1` into its blocks
`ε_b (k' − 1) ε_a`. Every block other than the one from `i` to `i + 1` has positive level
and is conjugated into `𝔓` by `s⁻¹` (`conj_swap_mem`, which applies `IsLev.conj` to `s⁻¹`,
monomial for the exchange by the hypothesis on `s⁻¹`, and to `(s⁻¹)⁻¹ = s`). The block from
`i` to `i + 1` equals `−n (ε_i p ε_i)`, which has level `i → i + e + 1`, and is also
conjugated into `𝔓`. So `s⁻¹ k' s − 1 ∈ 𝔓`.

`exists_diagonal`: the off-diagonal blocks of `u ∈ 𝔄` have positive level, so
`u − δ(u) ∈ 𝔓`. Then `u⁻¹ (u − δ(u)) ∈ 𝔓`, so `1 − u⁻¹ (u − δ(u))` is the underlying
endomorphism of a unit `g₁ ∈ U¹(𝔄)` (`LatticeChain.exists_mem_unitFiltration`); this
endomorphism equals `u⁻¹ δ(u)`. Put `μ = u g₁`. Its underlying endomorphism is
`u u⁻¹ δ(u) = δ(u)`, it lies in `U(𝔄)` as a product of elements of `U(𝔄)`, and
`μ⁻¹ u = g₁⁻¹ ∈ U¹(𝔄)`.

`mul_swap_subset`: write the middle factor `h₂ ∈ H` as `μ x k'`, where `μ` is the diagonal
part of its `D`-component (in `D` by hypothesis), and `x k'` is the root decomposition of
`μ⁻¹ h₂ ∈ U¹(𝔄)`. Then
`v h₂ s = (v (μ x μ⁻¹) v⁻¹) · (v s) · (s⁻¹ μ s) (s⁻¹ k' s)`.
Here `μ x μ⁻¹ − 1` still has level `i → i + 1` (conjugation by the block-diagonal `μ`), so
`v (μ x μ⁻¹) v⁻¹ ∈ U¹(𝔄)` by the ascent (`conj_mem_unitFiltration_one`, with the monomial
conditions on `v` and `v⁻¹`). Moreover
`s⁻¹ μ s ∈ D ∩ U(𝔄)` (`conj_swap_mem_order`) and `s⁻¹ k' s ∈ U¹(𝔄)`. All the outer factors
lie in `H`.

`IsMonomial.le_apply`: if `u s < t` for some `s ≥ t`, choose `v ∈ L_{u s}` with
`ε_{u s} v ∉ L_{u s + 1}`. Then `w⁻¹ ε_{u s} v ∈ L_s ⊆ L_t`, so `ε_{u s} v ∈ w L_t ⊆ L_t ⊆
L_{u s + 1}`, a contradiction.
