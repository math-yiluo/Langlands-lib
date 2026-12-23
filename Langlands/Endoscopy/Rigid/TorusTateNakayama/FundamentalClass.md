# A fundamental cocycle of a level as a cocycle of the finite Galois group

Kaletha's predicate `IsFundamentalCocycle inv i c` (`Rigid/TateNakayama.lean`) concerns a
function `c : Γ_{E/F} × Γ_{E/F} → K^×` whose values are fixed by `Gal(K/E)`, whose inflation to
`Γ = Gal(K/F)` is a `2`-cocycle, and whose inflated class has invariant `1/[E : F]`. The
Library's finite Tate–Nakayama theory (`LocalDuality.FiniteTensorStatement` and its proof
`finiteTensor`) is phrased instead for `2`-cocycles of the finite group `Gal(E/F)` with values in
the representation `unitsRepresentation F E` on `E^×`. This module converts the first kind of
data into the second, for `E = i.field` (module `Rigid/TorusTateNakayama/LevelField`).

## Contents

- `Level.fieldUnit i x hx`: a unit `x ∈ K^×` fixed by `Gal(K/E)`, as a unit of `E`;
  `Level.map_fieldUnit` says its image in `K^×` is `x`.
- `Level.quotEquiv_symm_restrict`: the inverse of `Γ_{E/F} ≃ Gal(E/F)` sends `σ|_E` to the
  class of `σ`.
- `Level.finiteCochain i c hc : Gal(E/F)² → E^×`, `(g, h) ↦ c(g, h)` read through
  `Γ_{E/F} ≃ Gal(E/F)`; `Level.finiteCochain_restrict`: its value at `(σ|_E, τ|_E)`, mapped to
  `K^×`, is `c(σ, τ)`.
- `Level.finiteCochain_mem`: if the inflation of `c` is a `2`-cocycle of `Γ`
  (`IsTwoCocycle`), then `Level.finiteCochain` is a `2`-cocycle of `Gal(E/F)`; the resulting
  element of `cocycles₂ (unitsRepresentation F E)` is `Level.finiteCocycle i c hc h2`.
- `Level.inv_finiteCocycle inv i c hc`: for any function
  `inv : H²(Γ, K^×) → ℚ/ℤ` and a fundamental cocycle `c` with respect to `inv`, the inflation
  to `Γ` (`BrauerComparison.relativeToContinuous`, followed by the identification
  `unitsModuleContinuousEquiv` of continuous cohomology with the cohomology of `unitsModule`)
  of the class of `Level.finiteCocycle` has `inv` equal to `1/[E : F]`. No hypothesis on `F`
  is needed; this is used both in the nonarchimedean and in the archimedean case.
- `Level.isFiniteFundamentalClass i c hc` (`F` a nonarchimedean local field): for a fundamental
  cocycle `c` with respect to the Library's invariant `GaloisCohomology.Local.invariant F K`,
  the class of `Level.finiteCocycle` is the fundamental class of `E/F` in the sense of
  `GaloisCohomology.Local.IsFiniteFundamentalClass` (relative invariant `1/[E : F]`); this is
  `Level.inv_finiteCocycle` for `inv = invariant F K`.

## Proofs

`Level.finiteCochain_mem`: every element of `Gal(E/F)` is a restriction `σ|_E`
(`AlgEquiv.restrictNormalHom_surjective`), and the cocycle identity at `(σ|_E, τ|_E, ρ|_E)`
maps, by `Level.finiteCochain_restrict` and the compatibility `σ|_E(x) = σ(x)` for `x ∈ E`, to
the cocycle identity of `c` at `(σ, τ, ρ)` in `K^×`; the map `E^× → K^×` is injective.

`Level.inv_finiteCocycle`: by
`exists_cocycle_relativeToContinuous_H2π`, the inflation of the class of `Level.finiteCocycle`
is represented by a continuous cocycle `w` whose values are those of the finite cocycle at the
restrictions; by `Level.finiteCochain_restrict` these are the values of `c`, so `w` is the
cocycle that `IsFundamentalCocycle` asserts to have invariant `1/[Γ : N]`. Finally
`[Γ : N] = [E : F]` (`IntermediateField.finrank_eq_fixingSubgroup_index` with
`Level.fixingSubgroup_field`).

`Level.isFiniteFundamentalClass`: the relative invariant `finiteInvariant F E K` of a finite
class is by definition the invariant of its inflation, so this is `Level.inv_finiteCocycle`
for `inv = invariant F K`.
