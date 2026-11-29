# The tame closure of the end field as a union of radical extensions

The module `Langlands.Correspondence.Laumon.EndTameRoots` describes the tame closure
`endTameField k` (from `Langlands.Correspondence.Laumon.TameCovers`) of the end field
`F = endField k` inside its separable generic closure `Ω = endGenericClosure k`.
`endTameField k` is generated over `F` by the constants `endConstants k` and by the `N`-th roots
of the uniformizer `t` (the image of `endUniformizer k .zero`) for `N ≥ 1` prime to the
characteristic. "A tame root" below means an element `ϖ ∈ Ω` with `ϖ ^ N = t` for such an `N`.

## For any field `k`

- `mem_endTameField_of_forall_wildInertia`: an element of `Ω` fixed by every element of the wild
  inertia `endWildInertia k` lies in `endTameField k`. This is infinite Galois theory
  (`InfiniteGalois.fixedField_fixingSubgroup`), since `Ω / F` is Galois
  (`endGenericClosure_isGalois`) and `endWildInertia k` is by definition the fixing subgroup of
  `endTameField k`.
- `adjoin_tameRoot_le_endTameField`: `F(ϖ) ≤ endTameField k` for a tame root `ϖ`.

## For algebraically closed `κ`

- `endConstants_mem_bot`: every element of `endConstants κ` lies in the image of `F`. The
  constants are the algebraic closure of `κ` in `Ω`, which is `κ` itself
  (`IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic`), and `κ` maps to `Ω` through `F`.
- `mem_bot_of_pow_eq_one`: hence every root of unity `ζ ^ M = 1`, `M ≥ 1`, of `Ω` lies in the
  image of `F` (it is algebraic over `κ`, a root of `X ^ M - 1`).
- `mem_adjoin_of_pow_eq_pow`: if `ϖ' ^ M = (ϖ ^ d) ^ M` with `ϖ ≠ 0`, `M ≥ 1`, then
  `ϖ' ∈ F(ϖ)`, because `ϖ' = (ϖ' / ϖ ^ d) · ϖ ^ d` and the quotient is a root of unity.
- `algebraMap_endUniformizer_ne_zero`: `t ≠ 0` in `Ω`.
- `exists_tameRoot_adjoin_le`: for tame roots `ϖ₁ ^ N₁ = t` and `ϖ₂ ^ N₂ = t` there is a tame
  root `ϖ ^ (N₁ N₂) = t` (`Ω` is separably closed and `X ^ (N₁ N₂) - t` is separable, as `N₁ N₂`
  is prime to the characteristic; `IsSepClosed.exists_pow_nat_eq`) with `F(ϖ₁) ≤ F(ϖ)` and
  `F(ϖ₂) ≤ F(ϖ)`: `ϖ ^ N₂` is an `N₁`-th root of `t` and `ϖ ^ N₁` an `N₂`-th root, so the
  previous item applies.
- `exists_tameRoot_of_finite`: **every finite subset of `endTameField κ` lies in a single
  `F(ϖ)` for a tame root `ϖ`.** The fields `F(ϖ)` form a directed family (previous item) whose
  supremum contains the generators of `endTameField κ` (the constants lie in `F`, each tame root
  in its own `F(ϖ)`), so `endTameField κ` lies in their union (`coe_iSup_of_directed`), and a
  finite subset lies in one member (`Directed.finset_le`).

This is the classical description of the tame closure of a henselian discretely valued field with
algebraically closed residue field as the union of the Kummer extensions `F(t ^ (1/N))`, `p ∤ N`.
The module proves it directly from the definition of `endTameField`, without valuation theory;
no published statement is followed.
