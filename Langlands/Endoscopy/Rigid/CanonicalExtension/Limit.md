# Passing to the limit along a cofinal tower of levels

A compatible system of level cocycles along a cofinal sequence of levels glues to one
continuous `u(K)`-valued `2`-cocycle. This is the cochain-level form of the passage
`H²(Γ, u) = lim H²(Γ, u_{E/F,n})` in Kaletha's proof of Theorem 3.1 (T. Kaletha, *Rigid inner
forms of real and p-adic groups*, Ann. of Math. 184 (2016), printed pp. 571–572; source id
`kaletha-rigid-inner-forms-2016`), which cites Neukirch–Schmidt–Wingberg Corollary 2.7.6.
Kaletha's proof also works along a tower: a tower `F = E_0 ⊂ E_1 ⊂ ⋯` of finite Galois
extensions with union `F̄` and a cofinal sequence `n_k`. This file needs no `lim¹` vanishing
because it glues cocycles that are already compatible, not classes.

## Tower

- `levelProj_smul` from `LevelTopology` gives Galois equivariance of the projection to each level.
- `cast_mul_div_order`: for `i = (E/F, n) ≤ j = (E'/F, m)` the invariants `a/n` and
  `a (m/n) / m` are equal. This is the comparison of the characters `a · N_{E/F}` and
  `a (m/n) · N_{E'/F}` of `levelCharacter_transitionU_mul`.
- `LevelTower F K`: a sequence of levels `level 0 ≤ level 1 ≤ ⋯` (`le_succ`) such that every
  level lies below some `level m` (`exists_le`). `LevelTower.le_of_le` gives monotonicity,
  `LevelTower.index i` is some `m` with `i ≤ level m` (`le_index`).
- `LevelTower.IsCompatible x`: a family `x m ∈ u_{level m}(K)` with
  `transitionU (x (m + 1)) = x m`. Then `transitionU (x m') = x m` for `m ≤ m'`
  (`IsCompatible.transitionU_of_le`), and the images of `x m` and `x m'` agree at every level
  below both (`IsCompatible.transitionU_eq`).
- `LevelTower.limit x hx`: the point of `u(K)` whose component at `i` is the image of
  `x (index i)`. It is a compatible family by `transitionU_comp` and
  `IsCompatible.transitionU_eq`. Its component at any `i ≤ level m` is the image of `x m`
  (`levelProj_limit_of_le`), in particular `x m` at `level m` (`levelProj_limit`).
- `LevelTower.U_ext`: points of `u(K)` with the same components at every `level m` are equal.
  Every other component is the image of one of these.

## Compatible cocycles

- `CompatibleCocycles T`: locally constant `2`-cocycles `c m` with values in `u_{level m}`
  (`IsTwoCocycle`) with `transitionU (c (m + 1) σ τ) = c m σ τ`.
- `CompatibleCocycles.toFun`: `(σ, τ) ↦ limit (fun m => c m σ τ)`, with components
  `levelProj_toFun` and `levelProj_toFun_of_le`.
- `CompatibleCocycles.toUCocycle`: this function is a `UCocycle F K`. It is continuous because
  each component at `i` is the composition of the locally constant `c (index i)` with a
  transition map. The cocycle identity holds at every `level m`, where it is that of `c m`,
  hence in `u(K)` by `U_ext`.
- `CompatibleCocycles.hasInvariant`: if every `c m` pairs with each invariant character
  `a · N` of `level m` to the invariant `-a/n_m`, then for every level `i ≤ level m` and every
  invariant character `a · N_{E/F}` of `i`, the cocycle
  `(σ, τ) ↦ (a · N_{E/F})(toFun σ τ)_i` has invariant `-a/n`. The `i`-component of `toFun` is
  the transition image of `c m`, so this cocycle is `a (m/n) · N` applied to `c m`
  (`levelCharacter_transitionU_mul`), and `cast_mul_div_order` identifies the invariants.
