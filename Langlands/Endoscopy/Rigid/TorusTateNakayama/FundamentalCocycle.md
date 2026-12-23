# Fundamental cocycles exist at every level

Kaletha's construction of the Tate–Nakayama isomorphism for tori (Kaletha, *Rigid inner forms
of real and p-adic groups*, §4.3 and the proof of Theorem 4.8) starts from a *fundamental
cocycle* at a level `(E/F, n)`: in the Library's formulation (`IsFundamentalCocycle inv i c`,
`Rigid/TateNakayama.lean`), a function `c : Γ_{E/F} × Γ_{E/F} → K^×` whose values are fixed
by `Gal(K/E)`, whose inflation to `Γ = Gal(K/F)` is a locally constant `2`-cocycle, and whose
class has invariant `1/[E : F]` under the local invariant `inv`. This module proves that such a
cocycle exists at every level, for every local invariant (`IsLocalInvariant`,
`Rigid/Gerbe.lean`).

This module goes in the opposite direction from `Rigid/TorusTateNakayama/FundamentalClass`,
which turns a fundamental cocycle into a `2`-cocycle of the finite group `Gal(E/F)`.

## Contents

- `Level.liftCochain i a : Γ_{E/F} → Γ_{E/F} → K^×` for a `2`-cocycle
  `a ∈ cocycles₂ (unitsRepresentation F E)` of `Gal(E/F)` with values in `E^×`, where
  `E = i.field`: the value of `a` at the pair read through `Level.quotEquiv`, mapped to `K^×`.
- `Level.liftCochain_fixed`: its values are fixed by `Gal(K/E)`.
- `Level.isLocallyConstant_quot`: every function on `Γ_{E/F} × Γ_{E/F}`, read on `Γ × Γ`, is
  locally constant, since `Γ_{E/F}` is the quotient by an open subgroup and is discrete.
- `Level.liftCochain_smul`: `σ ∈ Γ` acts on a value of `Level.liftCochain` through its
  restriction `σ|_E` (`AlgEquiv.restrictNormal_commutes`).
- `Level.isTwoCocycle_liftCochain`: read on `Γ`, `Level.liftCochain i a` satisfies
  `IsTwoCocycle`. The cocycle identity is Mathlib's `mem_cocycles₂_iff` for `a` at the
  restrictions, mapped to `K^×` by `unitInclusion`.
- `Level.hasInvariant_liftCochain inv i a ha`: if `inv` of the inflation of the class of `a`
  (`BrauerComparison.relativeToContinuous` followed by `unitsModuleContinuousEquiv`) is
  `1/[E : F]`, then `Level.liftCochain i a` has invariant `1/[Γ : Gal(K/E)]`. The cocycle of
  `unitsModule F K` that witnesses this is the one from
  `exists_cocycle_relativeToContinuous_H2π`, whose values are those of `Level.liftCochain`;
  the index equals the degree by `IntermediateField.finrank_eq_fixingSubgroup_index` and
  `Level.fixingSubgroup_field`.
- `Level.isFundamentalCocycle_liftCochain`: these three facts together, i.e.
  `IsFundamentalCocycle inv i (i.liftCochain a)`.
- `Level.exists_isFundamentalCocycle_invariant` (for `F` a nonarchimedean local field, with the
  Library's invariant `GaloisCohomology.Local.invariant F K`): a fundamental cocycle exists at
  every level. It lifts a cocycle representing the fundamental class of `E/F` given by
  `GaloisCohomology.Local.existsUnique_finiteFundamentalClass`; the defining property
  `IsFiniteFundamentalClass` is exactly the hypothesis of `Level.isFundamentalCocycle_liftCochain`.
- `Level.exists_isFundamentalCocycle_of_archimedean` (for `F ≅ ℝ` or `F ≅ ℂ`, a local invariant
  whose nonzero values are `1/2`): a fundamental cocycle exists at every level. If the subgroup
  of the level is all of `Γ`, the index is `1` and the constant cocycle `1` works
  (`hasInvariant_one`). Otherwise `F ≅ ℝ`, the subgroup is trivial, `Γ_{E/F} = Γ = {1, c}`
  with `c` complex conjugation, the index is `2` (`card_eq_two_of_real`), and the cocycle
  `orderTwoCocycle c (-1)` (value `-1` at `(c, c)`, `1` elsewhere, `Rigid/LevelArchimedean.lean`)
  works: it is not a coboundary since `-1` is not of the form `z c(z)`
  (`not_isTwoCoboundary_of_orderTwoValue_eq_neg_one`), so its invariant is `1/2`.
- `exists_isFundamentalCocycle hinv i`: for every `inv` with `IsLocalInvariant F K inv` and
  every level `i`, there is `c` with `IsFundamentalCocycle inv i c`. The proof is by cases on
  `IsLocalInvariant`: the nonarchimedean case is
  `Level.exists_isFundamentalCocycle_invariant`, and in the archimedean case the invariant
  `y ↦ if y = 0 then 0 else 1/2` has nonzero values `1/2`.
