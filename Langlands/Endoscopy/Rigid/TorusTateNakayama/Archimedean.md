# The Tate–Nakayama isomorphism of a torus over `ℝ` or `ℂ`

For a torus `T` over a local field `F`, Kaletha (*Rigid inner forms of real and p-adic groups*,
§4.1, proof of Theorem 4.8) uses the Tate–Nakayama isomorphism `H¹(Γ, T(K)) ≃ (Y_Γ)_tor`,
`Y = X_*(T)`, in its explicit form: for a level `i` (an open normal subgroup `N` of
`Γ = Gal(K/F)` with an integer `n`; `E = K^N`) whose subgroup fixes `Y`, and a fundamental
cocycle `c` of the level (`IsFundamentalCocycle`, `Rigid/TateNakayama.lean`), the inverse
isomorphism sends the class of `λ ∈ Y` to the class of the cochain
`σ ↦ ∏_{τ ∈ Γ_{E/F}} λ(c(τ, σ))` (`tateNakayamaCochain`). The module
`Rigid/TorusTateNakayama/Nonarchimedean` proves this for nonarchimedean `F`; this module proves
it for `F ≅ ℝ` or `F ≅ ℂ`, with any local invariant whose nonzero values are `1/2` (the
archimedean local invariants of `IsLocalInvariant`, `Rigid/GerbeStatement.lean`, are of this
kind).

Over `ℝ` and `ℂ` the Library has no fundamental class of finite extensions of the kind used in
the nonarchimedean case. Instead the class of a fundamental cocycle is shown directly to have
the class formation properties (`Tate.IsTateClass`), which is all the finite Tate–Nakayama
theorem `LocalDuality.finiteTensor` needs.

## Contents

- `groupCohomology_map_top_bijective A n`: restriction `Hⁿ(G, A) → Hⁿ(⊤, A)` to the subgroup
  `⊤` is bijective.
- `isTateClass_of_card_le_two A a hG h1 h2`: for a finite group `G` with `|G| ≤ 2`, a
  representation `A` with `H¹(G, A) = 0` and `a ∈ H²(G, A)` such that, if `|G| = 2`, `a` has
  order `2` and generates `H²(G, A)`, the class `a` satisfies `IsTateClass A a` (on every
  subgroup `S`: `H¹(S, A) = 0`, the restriction of `a` has order `|S|` and generates `H²(S, A)`).
- `Level.exists_torusClassEquiv i T hT hY α hα` (any field `F`): for a level `i` whose subgroup
  fixes `Y` and a class `α ∈ H²(Gal(E/F), E^×)` with `IsTateClass`, there is an isomorphism
  `d : H¹(F, T) ≃ (Y_Γ)_tor` (`TorusH1`, `TorusClasses`) such that
  - if `Gal(E/F)` is trivial, `(Y_Γ)_tor` is trivial;
  - for every `c` whose finite cocycle `Level.finiteCocycle` (module
    `Rigid/TorusTateNakayama/FundamentalClass`) represents `α`, every `ξ ∈ (Y_Γ)_tor` and every
    `λ ∈ Y` with class `ξ`, there is a locally constant cocycle `z` equal to
    `tateNakayamaCochain i c λ` with `d⁻¹(ξ) = [z]`.
- `Level.finiteCocycle_class_eq hinv i hc hc'`: two fundamental cocycles of the same level, for
  a local invariant `inv` (`IsLocalInvariant F K inv`), have the same finite class.
- `card_le_two_of_archimedean hF`: for `F ≅ ℝ` or `F ≅ ℂ`, `|Gal(K/F)| ≤ 2`.
- `rationalClass_half_ne_zero`: `1/2 ≠ 0` in `ℚ/ℤ`.
- `Level.isTateClass_of_archimedean hF hinv hhalf i c hc`: for `F ≅ ℝ` or `F ≅ ℂ` and a local
  invariant whose nonzero values are `1/2`, the finite class of a fundamental cocycle `c` of a
  level satisfies `IsTateClass`.
- `botOpenNormalSubgroup hF`: the trivial subgroup of `Gal(K/F)`, open because `Gal(K/F)` is
  finite and discrete; `archimedeanLevel hF` is the level `(⊥, 1)`, with `E = K`.
- `exists_tateNakayama_of_archimedean hF hinv hhalf T hT`: for `F ≅ ℝ` or `F ≅ ℂ` and a local
  invariant whose nonzero values are `1/2`, there is one isomorphism
  `d : H¹(F, T) ≃ (Y_Γ)_tor` such that for **every** level `i` whose subgroup fixes `Y`, every
  fundamental cocycle `c` of `i`, every `ξ ∈ (Y_Γ)_tor` and every `λ ∈ Y` with class `ξ`, there
  is a locally constant cocycle `z` equal to `tateNakayamaCochain i c λ` with `d⁻¹(ξ) = [z]`.
  This is the same statement as `IsTorusClassMap.tateNakayama` in the nonarchimedean module.

## Proofs

`groupCohomology_map_top_bijective`: the restriction map equals the map of `groupCohomology.mapIso`
for the isomorphism `⊤ ≃* G` (`Subgroup.topEquiv`) and the identity of `A`
(`groupCohomology.map_congr`), so it is a linear equivalence.

`isTateClass_of_card_le_two`: if `|S| ≤ 1`, `S` is trivial, `H¹(S, A)` and `H²(S, A)` vanish
(`isZero_groupCohomology_succ_of_subsingleton`) and everything holds with `|S| = 1`. Otherwise
`|S| = |G| = 2`, so `S = ⊤`; restriction to `⊤` is bijective in degrees `1` and `2`, which
transports `H¹ = 0`, the order of `a` (`addOrderOf_injective`) and generation (restriction is
additive, `map_zsmul`).

`Level.exists_torusClassEquiv`: this repeats the construction of the nonarchimedean module
without its fundamental class. `E` splits `T` (`Level.isSplitTorus_field`), so the cocharacter
module `D` of `T` over `E` is free of finite rank. `LocalDuality.finiteTensor` applied to `α`
gives `e : H¹(Gal(E/F), E^× ⊗ D) ≃ (D_{Gal(E/F)})_tor` with the explicit inverse through
`normZeroCochain`; `LocalDuality.torusSplitting` identifies `H¹(Gal(E/F), E^× ⊗ D)` with
`H¹(F, T)` through `s`, sending a cocycle to the class of a locally constant cocycle with the
inflated values; and `exists_torsionTransport` (module `Rigid/TorusTateNakayama/Explicit`)
transports torsion coinvariants along `D ≃ Y` (`cocharacterLattice.towerExtension`) through
`Γ → Gal(E/F)`, giving `q`. Then `d = q ∘ e⁻¹ ∘ s⁻¹`
(`s.symm.trans (toMultiplicative (e.symm.trans q))`). For trivial `Gal(E/F)`,
`H¹(Gal(E/F), E^× ⊗ D) = 0` and `e.symm.trans q` is surjective, so `(Y_Γ)_tor` is trivial. For
the explicit formula, the cocycle produced by `finiteTensor` for `q⁻¹(ξ)` and the preimage of
`λ` in `D` is `normZeroCochain`; its inflation is `tateNakayamaCochain i c λ` by
`Level.relativeExtend_normZeroCochain` (module `Explicit`).

`Level.finiteCocycle_class_eq`: both finite classes have inflation with invariant `1/[E : F]`
(`Level.inv_finiteCocycle`); `inv` is injective (`IsLocalInvariant.injective`), so are
`unitsModuleContinuousEquiv` and inflation in degree two
(`relativeToContinuous_two_injective`).

`card_le_two_of_archimedean`: `Gal(K/F)` has two elements for `F ≅ ℝ` (`card_eq_two_of_real`)
and one for `F ≅ ℂ` (`ArchimedeanGalois.eq_one_of_complex`).

`rationalClass_half_ne_zero`: `1/2 = k` with `k ∈ ℤ` would give `2k = 1` in `ℤ`.

`Level.isTateClass_of_archimedean`: let `J` be `inv` composed with inflation to `Γ`. It is
injective and additive (as `inv` and inflation are), and `J(α) = 1/[E : F]` for the finite class
`α` of `c` (`Level.inv_finiteCocycle`). Every value of `J` is `0` or `1/2` by hypothesis.
`Gal(E/F) ≅ Γ_{E/F}` (`Level.quotEquiv`) is a quotient of `Gal(K/F)`, so it has order at most
two, and `H¹(Gal(E/F), E^×) = 0` (`finiteRelativeH1Vanishing`). If `|Gal(E/F)| = 2`, then
`[E : F] = 2` (`IsGalois.card_aut_eq_finrank`) and `J(α) = 1/2`: `α ≠ 0` since `1/2 ≠ 0`,
`J(2α) = 1/2 + 1/2 = 0 = J(0)` gives `2α = 0`, so `α` has order `2`; any `y` has `J(y) = 0` or
`1/2`, hence `y = 0·α` or `y = 1·α`. Then `isTateClass_of_card_le_two` applies.

`exists_tateNakayama_of_archimedean`: let `i₀ = (⊥, 1)` and `c₀` a fundamental cocycle of `i₀`
(`exists_isFundamentalCocycle`, module `Rigid/TorusTateNakayama/FundamentalCocycle`). The
subgroup `⊥` fixes `Y`, and the finite class of `c₀` has `IsTateClass`, so
`Level.exists_torusClassEquiv` gives `d`. For a level `i = (N, n)`:
- if `N = ⊥`, then `i` differs from `i₀` at most in the integer `n`, which
  `IsFundamentalCocycle`, the finite cocycle and `tateNakayamaCochain` do not involve; so `c` is
  a fundamental cocycle of `i₀`, its finite class equals that of `c₀`
  (`Level.finiteCocycle_class_eq`), and the explicit formula of `Level.exists_torusClassEquiv`
  for `d` applies to `c`;
- if `N ≠ ⊥`, then `N` contains a nontrivial element; `F ≅ ℂ` is excluded since `Gal(K/F)` is
  trivial, and for `F ≅ ℝ` the only nontrivial element is complex conjugation
  (`ArchimedeanGalois.eq_one_or_eq_conj`), so `N = Gal(K/F)`. Then `Γ_{E/F}` and `Gal(E/F)` are
  trivial, and `Level.exists_torusClassEquiv` for `i` and the finite class of `c` gives a
  locally constant cocycle `z` equal to `tateNakayamaCochain i c λ` and shows that `(Y_Γ)_tor`
  is trivial; hence `ξ = 0` and `d⁻¹(ξ) = 1 = [z]`, where `[z] = 1` is the value at `0` of the
  second isomorphism.
