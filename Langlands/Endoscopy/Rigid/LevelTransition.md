# Transition maps and auxiliary maps at the finite levels of `u`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), 559–632 (source id `kaletha-rigid-inner-forms-2016`), §3.1 (printed pp. 570–572)
and the proof of Theorem 3.1 (p. 571). The definitions of `Level F K`, `LevelMaps`,
`levelR`, `levelDiagonal`, `LevelU`, `transitionMaps` and `transitionU` are those of
`Langlands.Endoscopy.Rigid.Gerbe`; this file proves elementary facts about them that the
proof of `H¹(Γ, u) = 0` uses. Throughout `K/F` is Galois and `Γ = Gal(K/F)`.

## The order on levels

- `Level.le_refl`, `Level.refinement_trans`: the relation `(N, n) ≤ (N', m)` (`N' ≤ N`, `n ∣ m`) is
  reflexive and transitive.
- `Level.commonRefinement i j = (N_i ∩ N_j, lcm(n_i, n_j))` is an upper bound of `i` and `j`
  (`le_commonRefinement_left/right`).
- `Level.scale j D = (N_j, n_j · D)` keeps the subgroup and multiplies the order;
  `Level.le_scale : j ≤ j.scale D`.

## Composition of transition maps

- `quotMap_comp`: the projections `Γ ⧸ N'' → Γ ⧸ N' → Γ ⧸ N` compose to the projection.
- `transitionMaps_comp`: for `i ≤ j ≤ k`, the map (3.2) for `j → i` composed with the one
  for `k → j` is the one for `k → i`. The fibre of `Γ ⧸ N_k → Γ ⧸ N_i` over `a` is the
  disjoint union of the fibres of `Γ ⧸ N_k → Γ ⧸ N_j` over the points of the fibre of
  `Γ ⧸ N_j → Γ ⧸ N_i` over `a` (`Finset.prod_fiberwise_of_maps_to`), and the exponents
  multiply: `(n_k / n_j)(n_j / n_i) = n_k / n_i` for `n_i ∣ n_j ∣ n_k` (a private
  arithmetic lemma of the file).
- `transitionU_comp`, `transitionU_self`: the induced maps on `u_{E/F,n}` compose, and the
  identity level gives the identity (for `i ≤ i` every fibre is a single point and the
  exponent is `1`).

## Finiteness

`levelR i` is finite (its elements are maps from the finite set `Γ ⧸ N` to the finite group
`μ_n(K)`, embedded as maps into `rootsOfUnity n K`), hence so is `LevelU i`, which with its
discrete topology is compact. These are instances.

## Scaling the order

`transitionMaps_scale`: for `j = (N, n)` and `j.scale D = (N, nD)` the projection
`Γ ⧸ N → Γ ⧸ N` is the identity, every fibre is a single point, and the transition map is
`f ↦ f^D`.

## Units of `K` under `Γ`

`units_map_mul`, `units_map_one`, `units_map_inv_map`, `units_map_map_inv`: the action
`σ ↦ Units.map σ` of `Γ` on `Kˣ` is an action. `smul_quot_mk` (`σ · τN = στN`) and
`smul_one_quot_of_mem` (`ν` in `N` fixes the coset `N`) describe the action on `Γ ⧸ N`.

## Constant, induced and norm maps

For a level `i = (N, n)`:

- `levelConst i : Kˣ →* LevelMaps i` sends `c` to the constant map; it commutes with the
  action (`smul_levelConst`) and lands in the diagonal when `c^n = 1`
  (`levelConst_mem_levelDiagonal`).
- `levelInv i e` is the map `σN ↦ σ(e)` (defined with a chosen representative of the coset).
  When `e` is fixed by `N` it does not depend on the representative (`levelInv_apply_mk`) and
  is `Γ`-invariant (`smul_levelInv`). Conversely a `Γ`-invariant map `f` satisfies
  `f(σN) = σ(f(N))` (`apply_mk_eq_of_smul_eq`), its value at the trivial coset is fixed by
  `N` (`apply_one_fixed_of_smul_eq`) and `f = levelInv i (f 1)`
  (`eq_levelInv_of_smul_eq`). This is the identification
  `Maps(Γ_{E/F}, Kˣ)^Γ = Eˣ` underlying Shapiro's lemma.
- `levelNorm i : LevelMaps i →* Kˣ`, `f ↦ ∏_{x ∈ Γ ⧸ N} f(x)`, commutes with the action
  (`levelNorm_smul`: reindex the product by the permutation `x ↦ σ⁻¹ x` of `Γ ⧸ N`) and sends the constant map `c` to
  `c^{[Γ : N]}` (`levelNorm_levelConst`).
