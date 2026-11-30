# Finiteness of the relative Hecke class on a division algebra from levels at the places of `Ω`

Module `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassPlaceLevelReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

The module states and proves the conditional reduction

```
DivisionOutsideComponentsPlaceLevelStatement →
  DivisionAlgebraRelativeHeckeClassFinitenessStatement
```

The proposition is `DivisionAlgebraRelativeHeckeClassPlaceLevelReductionStatement`, and its proof
is `divisionAlgebraRelativeHeckeClassPlaceLevelReduction`. The conclusion is exactly
`DivisionAlgebraRelativeHeckeClassFinitenessStatement` (module
`Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement`): for the units `G'`
of a central division algebra `A` over a number field `E`, only finitely many members of a Hilbert
sum decomposition of `L²([G'])` lie in the Hecke class of an irreducible summand `T₀` of
`L²([G'])` off `Ω`. The single premise is
`DivisionOutsideComponentsPlaceLevelStatement` (module
`Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement`), the Corollary of
Deligne–Kazhdan–Vignéras B.1.e at one place: for each `v ∈ Ω` there is an open subgroup
`U ≤ G'(E_v)` that fixes a nonzero vector in every irreducible closed invariant subspace of
`L²([G'])` with prescribed spherical Hecke characters `χ p hp` at the finite places `p ∉ Ω` and an
isometric `G'(E_∞)`-equivariant copy of a prescribed irreducible representation `σ` of
`G'(E_∞)`. The module states this premise as a hypothesis and does not prove it, so it gives no
unconditional proof of the finiteness of the relative Hecke class.

| Declaration | Kind | Source |
| --- | --- | --- |
| `divisionOutsideComponentsCommonLevel_of_placeLevel` | theorem (proved) | internal |
| `DivisionAlgebraRelativeHeckeClassPlaceLevelReductionStatement` | definition (statement) | internal |
| `divisionAlgebraRelativeHeckeClassPlaceLevelReduction` | theorem (proved) | internal |

## Notation

As in `Langlands.Automorphic.DivisionOutsideComponentsCommonLevelStatement`:
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` with `hG' : IsConnectedReductive G'`;
`L²([G'])` is `Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')`, and
`R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'` is the
right regular representation of `G'(𝔸_E)` on it. `AdelicGroupPoints.ofPlace E G' (.inr v)`,
`AdelicGroupPoints.ofFinite E G'` and `AdelicGroupPoints.ofInfinite E G'` include `G'(E_v)`,
`G'(𝔸_{E,f})` and `G'(E_∞)` into `G'(𝔸_E)`.

## From levels at the places of `Ω` to one level

`divisionOutsideComponentsCommonLevel_of_placeLevel` proves
`DivisionOutsideComponentsPlaceLevelStatement → DivisionOutsideComponentsCommonLevelStatement`
(the latter in module `Langlands.Automorphic.DivisionOutsideComponentsCommonLevelStatement`). The
two propositions have the same data `E`, `A`, `Ω`, `s`, `χ`, `σ` and the same three conditions on
a subspace `T` of `L²([G'])`; the first gives an open subgroup of `G'(E_v)` for each `v ∈ Ω`, the
second one open subgroup `L` of `G'(𝔸_{E,f})`, fixing a nonzero vector of `T` under `R' ∘ ofPlace`,
respectively `R' ∘ ofFinite`.

The proof fixes the data and applies `commonLevel_of_placeLevels` (module
`Langlands.Automorphic.DivisionHeckeClassCommonLevelAssembly`) to the set `𝒯` of subspaces `T`
of `L²([G'])` that

* are irreducible subrepresentations of `R'`,
* have the spherical Hecke character `χ p hp` for `divisionL2LocalAction hG' p (s p hp)` at every
  finite place `p ∉ Ω` (`HasSphericalHeckeCharacterOn`), and
* contain the image of a linear isometry `f : H →ₗᵢ[ℂ] L²([G'])` with
  `f (σ g x) = R' (ofInfinite g) (f x)`.

The three hypotheses of `commonLevel_of_placeLevels` hold: the members of `𝒯` are irreducible by
the first condition; at `p ∉ Ω` they have a spherical Hecke character, namely `χ p hp`, by the
second; and for `v ∈ Ω` the open subgroup `U` given by the premise fixes a nonzero vector of every
member of `𝒯` under `R' ∘ ofPlace (.inr v)`. The resulting open subgroup `L` of `G'(𝔸_{E,f})`
fixes a nonzero vector of every member of `𝒯` under `R' ∘ ofFinite`, which is the conclusion of
`DivisionOutsideComponentsCommonLevelStatement` once the three conditions are bundled into
membership in `𝒯`.

## The reduction

`divisionAlgebraRelativeHeckeClassPlaceLevelReduction` takes a proof of
`DivisionOutsideComponentsPlaceLevelStatement` and applies
`divisionAlgebraRelativeHeckeClassFinitenessReduction` (module
`Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction`) to

1. `DivisionOutsideComponentsCommonLevelStatement`, obtained from the premise by
   `divisionOutsideComponentsCommonLevel_of_placeLevel`;
2. `RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement`, proved by
   `Langlands.Global.RestrictionSplitCentre.compactQuotientFixedLevelFiniteness` (module
   `Langlands.Global.CompactQuotientFixedLevelFinitenessProof`);
3. `RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement`, proved by
   `Langlands.Global.RestrictionSplitCentre.compactQuotientArchimedeanIsotypic` (module
   `Langlands.Global.CompactQuotientArchimedeanIsotypicProof`).

These are the three premises of that reduction, whose conclusion is the finiteness of the relative
Hecke class. The second and third premises are proved theorems in the imported modules, so the
only remaining hypothesis is `DivisionOutsideComponentsPlaceLevelStatement`.

## Implementation notes

As in `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction`, the module
makes the unit group scheme `FiniteAlgebraUnits.groupScheme` locally irreducible
(`attribute [local irreducible]`, with `set_option allowUnsafeReducibility true`), so that
unification compares its arguments instead of unfolding it. It restores the two instances it needs
as the local instances `divisionPlaceLevelUnitsIsAffine` and `divisionPlaceLevelUnitsSmooth`,
from `FiniteAlgebraUnits.groupScheme_isAffine` and `FiniteAlgebraUnits.groupScheme_smooth`. The
existential statements are transformed with `Exists.imp` in term mode; destructuring them with
`obtain` was much slower to elaborate.

## Provenance

The decomposition follows the Markdown of `DivisionAlgebraRelativeHeckeClassFinitenessStatement`
and of `DivisionOutsideComponentsCommonLevelStatement`: the common level of the members of the
relative Hecke class is assembled from levels at the finitely many places of `Ω`, as in the
Corollary of DKV B.1.e, where a level `K_S` is produced at the places of a finite set `S`. The
module uses no literature assertion beyond the premise `DivisionOutsideComponentsPlaceLevelStatement`
and the Library results named above; the Markdown of each of them gives its mathematical argument
and sources.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.e, Lemma and Corollary, printed pp. 80–81.
