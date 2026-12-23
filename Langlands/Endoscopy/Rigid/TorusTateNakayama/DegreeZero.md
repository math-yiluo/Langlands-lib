# Tate–Nakayama in degree zero for tori

In the proof of Theorem 4.8 of Kaletha (*Rigid inner forms of real and p-adic groups*, §4), the
bijectivity of `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` is deduced from a commutative diagram with
exact rows. Its right vertical map sends `λ ∈ Y^Γ` (`Y = X_*(S)`) to `λ ∪ c_k⁻¹`: the negative of
the Tate–Nakayama isomorphism `Y^Γ / N_k(Y) → H²(Γ_{E_k/F}, S(E_k))`, followed by inflation to
`H²(Γ, S)`. This module proves the injectivity of that map, in the explicit form of a fundamental
cocycle of a level: a `Γ`-fixed cocharacter `μ` whose cup product with the fundamental cocycle is
a coboundary on `Γ = Gal(K/F)` is a norm from `Y`.

## Contents

- `Level.isTateClass_finiteCocycle hinv i c hc`: for a local invariant `inv`
  (`IsLocalInvariant F K inv`, `Rigid/GerbeStatement.lean`) and a fundamental cocycle `c` of a
  level `i` (`IsFundamentalCocycle`, `Rigid/TateNakayama.lean`), with `E = i.field` and
  `Gal(E/F)` given a `Fintype` instance, the class in `H²(Gal(E/F), E^×)` of the finite cocycle
  `Level.finiteCocycle` (module `Rigid/TorusTateNakayama/FundamentalClass`) satisfies
  `Tate.IsTateClass`: on every subgroup, `H¹` vanishes and the restricted class has order equal
  to the order of the subgroup and generates `H²`.
- `Level.exists_eq_sum_of_isTwoCoboundary hinv i c hc hS hY mu hmu hcb`: let `S` be a torus
  over `F` (`hS : IsTorus S.toGrp`), `i` a level whose subgroup fixes every element of
  `Y = Ylat F K S` (`hY`), `c` a fundamental cocycle of `i`, and `μ ∈ Y` (the binder `mu`)
  fixed by all of `Gal(K/F)` (`hmu`). If the `2`-cochain
  `(σ, τ) ↦ cocharacterEval μ (c(σ, τ))` of `Gal(K/F)` with values in `S(K)` is a coboundary of
  a locally constant `1`-cochain (`IsTwoCoboundary`, `Rigid/GerbeStatement.lean`), then there
  is `y ∈ Y` with `μ = ∑_{τ ∈ i.Quot} τ̃ · y`, where `τ̃ = Quotient.out τ` is any lift of `τ` to
  `Gal(K/F)` and `·` is `torusAction F K S`.
- `Level.IsNormOnCoboundaries i c S` (a `Prop`): the conclusion of the previous theorem for all
  `Gal(K/F)`-fixed `μ ∈ Y` at once, for a cochain `c : i.Quot → i.Quot → K^×` of the level `i`
  and a group scheme `S` over `F`: whenever `(σ, τ) ↦ cocharacterEval μ (c(σ, τ))` is
  `IsTwoCoboundary`, `μ = ∑_{τ ∈ i.Quot} τ̃ · y` for some `y ∈ Y`.
- `Level.isNormOnCoboundaries hinv i c hc hS hY`: under the hypotheses of
  `Level.exists_eq_sum_of_isTwoCoboundary`, `i.IsNormOnCoboundaries c S` holds.

## Proofs

`Level.isTateClass_finiteCocycle` splits on the two cases of `IsLocalInvariant`. For a
nonarchimedean `F`, the finite class is the fundamental class of `E/F`
(`Level.isFiniteFundamentalClass`), and `localTateClass` with the Library's finite invariant
statement (`finiteInvariantStatement`) gives `IsTateClass`. For `F ≅ ℝ` or `F ≅ ℂ`,
`Level.isTateClass_of_archimedean` (module `Rigid/TorusTateNakayama/Archimedean`) applies, since
the archimedean local invariants only take the values `0` and `1/2`.

`Level.exists_eq_sum_of_isTwoCoboundary` reduces to `KottwitzSplit.section_surj` for the
splitting field `E` of `S` (split by `Level.isSplitTorus_field`, module
`Rigid/TorusTateNakayama/LevelField`).

1. Normalization. Let `a` be the finite cocycle of `c` and `a' = a − d(f₀)`, where `f₀` is the
   constant `1`-cochain with value `a(1, 1)`. Then `a'(g, h) = a(g, h) − g · a(1, 1)`, so
   `a'(1, 1) = 0`, and `a'` has the same class as `a` (`H2π_eq_iff`), hence is a Tate class.
2. Descent of `μ`. Extension of cocharacters from `E` to `K` is bijective
   (`cocharacterLattice.towerExtension_bijective`); let `m₀` be the cocharacter over `E` with
   extension `μ`. It is `Gal(E/F)`-invariant, by `KottwitzSplit.ext_act` (extension intertwines
   the two Galois actions) and the surjectivity of restriction `Gal(K/F) → Gal(E/F)`.
3. The cochain. Write the coboundary as `μ(c(σ, τ)) = σ b(τ) · b(στ)⁻¹ · b(σ)` with `b` locally
   constant, and let `w = μ(c(1, 1))`. Then `b'(σ) = b(σ) w⁻¹` is locally constant, and
   `b'(σ) · σ b'(τ) = b'(στ) · μ(a'(σ|_E, τ|_E))`, where `a'` is viewed in `K^×`. This uses
   `Level.finiteCochain_restrict` (the finite cochain at restrictions is `c`), the compatibility
   of the inclusion `E^× → K^×` with the Galois actions, `smul_cocharacterEval` with
   `σ μ = μ`, and a computation in the commutative group `S(K)`.
4. `KottwitzSplit.section_surj` applied to `a'`, `m₀` and `b'` gives `y` over `E` with
   `N(y) = m₀`, `N` the norm of `Gal(E/F)`. Its extension to `K` is the required element: the
   extension of `N(y) = ∑_{g ∈ Gal(E/F)} g y` is reindexed over `i.Quot` by `Level.quotEquiv`
   (the class of `σ` goes to `σ|_E`), and the extension of `(τ̃|_E) y` is `τ̃ · (extension of y)`
   by `KottwitzSplit.ext_act`.
