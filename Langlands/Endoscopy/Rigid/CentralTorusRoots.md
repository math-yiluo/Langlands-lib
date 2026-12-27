# Roots are trivial on central torus points

Module `Langlands.Endoscopy.Rigid.CentralTorusRoots`.

## Source

A standard fact on reductive groups (for example Milne, *Algebraic Groups*, 2017, §21): every root
of a maximal torus is trivial on the centre of the group. The module states it for points of an
`F`-torus whose image is central in the abstract group `G(K)` of `K`-points, `K` separably
closed. Such a point is not given as a point of the scheme-theoretic centre, so the module first
proves that it is one.

## Contents

- Local instances: the base change `G_K` of an affine group scheme `G` locally of finite type over
  `F` is affine and locally of finite type.
- `rationalCharacterEval_root_eq_one_of_mem_center`: let `K` be separably closed over `F`, `G` a
  group scheme over `F` with `G_K` connected reductive, and `i : T → G` a homomorphism from a
  commutative group scheme `T` over `F`. Suppose the image `i(y)` of `y ∈ T(K)` lies in the centre
  of the group `G(K)`. Then every root `α` of `T_K` in `G_K` (`α ∈ roots (i_K)`) takes the value
  `1` at the rational point of `T_K` corresponding to `y`. The value is computed with
  `rationalCharacterEval` and `basePointsEquiv F K T`.

## Proof

Write `t` for the rational point of `T_K` corresponding to `y`.

1. By `GaloisPointComparison.baseChangeCoeffEquiv_map` and `basePoints_eq_baseChangeCoeffEquiv'`,
   `basePoints` sends `i_K(t)` to `i(y)`.
2. `basePoints` is a group isomorphism and `i(y)` is central, so `i_K(t)` commutes with every
   rational point of `G_K`. The group `G_K` is smooth (`IsConnectedReductive.smooth`) and
   separated (it is affine). `mem_center_of_commute_rationalPoints` then puts `i_K(t)` in the
   scheme-theoretic centre of `G_K`.
3. `pointCharacters_root_eq_one_of_mem_center` gives `α(t) = 1` as a global unit of `Spec K`.
   The evaluation `characterEval` of the rational character `α` at `t` is this unit, by
   definition. Applying the identification `Γ(Spec K, 𝒪) ≅ K` gives the stated equality.
