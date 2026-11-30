# A common level for the Hecke class on a division algebra from levels at the places of `Ω`

Module `Langlands.Automorphic.DivisionHeckeClassCommonLevelReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

The module states and proves the conditional reduction

```
DivisionHeckeClassPlaceLevelStatement → DivisionHeckeClassCommonLevelStatement
```

The proposition is `DivisionHeckeClassCommonLevelReductionStatement`, and its proof is
`divisionHeckeClassCommonLevelReduction`. The conclusion is exactly
`Langlands.Automorphic.DivisionHeckeClass.DivisionHeckeClassCommonLevelStatement` (module
`Langlands.Automorphic.DivisionHeckeClassCommonLevelStatement`): for the units `G'` of a central
division algebra over a number field, one open subgroup `L` of `G'(𝔸_{E,f})` such that every
irreducible closed invariant subspace of `L²([G'])` in the Hecke class of a cuspidal
representation of `GL_n` off `Ω` (`IsInHeckeClass`) contains a nonzero `L`-fixed vector (adapted
from Deligne–Kazhdan–Vignéras 1984, B.1.d–e). The premise is stated in its module and proved
neither there nor here:

* `DivisionHeckeClassPlaceLevelStatement` (module
  `Langlands.Automorphic.DivisionHeckeClassPlaceLevelStatement`): under the same hypotheses, for
  every `v ∈ Ω` one open subgroup `U` of `G'(E_v)` such that every irreducible closed invariant
  subspace in the Hecke class contains a nonzero vector fixed by `U`, inserted at `v` (after the
  Corollary of DKV B.1.e).

This module therefore gives no unconditional proof of `DivisionHeckeClassCommonLevelStatement`.

## Notation

As in `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`:
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `hG' : IsConnectedReductive G'`,
`L²([G']) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')` and
`R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`.
`IsInHeckeClass hG' S Ω s sInf T` is the conjunction of a clause at the finite places `p ∉ Ω`
(a character `χ` of the spherical Hecke algebra with
`HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ` and the same for the
space of `S`) and an archimedean clause.

## The implemented proof

`exists_commonLevel_of_placeLevelStatement` proves the conclusion of
`DivisionHeckeClassCommonLevelStatement` for fixed data `E, r, S, A, Ω, s, sInf` and the
hypotheses on them, from the premise `hP`. Let `𝒯` be the set of the subspaces `T` of
`L²([G'])` that are irreducible subrepresentations of `R'` and satisfy
`IsInHeckeClass hG' S Ω s sInf T`. Apply `commonLevel_of_placeLevels` (module
`Langlands.Automorphic.DivisionHeckeClassCommonLevelAssembly`) to `hG'`, `Ω`, `s` and `𝒯`:

* the irreducibility hypothesis holds by definition of `𝒯`;
* the spherical hypothesis at a finite place `p ∉ Ω` is the first half of the clause of
  `IsInHeckeClass` at `p` (the character `χ` with `HasSphericalHeckeCharacterOn` for `T`);
* the level hypothesis at `v ∈ Ω` is the premise `hP`, applied to the same data and to `v`: it
  gives an open `U ≤ G'(E_v)` and, for every irreducible `T` in the Hecke class, a nonzero vector of
  `T` fixed by `U` at `v`.

This gives an open `L ≤ G'(𝔸_{E,f})` such that every member of `𝒯` has a nonzero vector fixed by
`R' (ofFinite b)` for `b ∈ L`, which is the conclusion. The theorem
`divisionHeckeClassCommonLevelReduction` introduces the premise and the data of
`DivisionHeckeClassCommonLevelStatement` and applies `exists_commonLevel_of_placeLevelStatement`.

The proof of `commonLevel_of_placeLevels` is described in the Markdown of
`DivisionHeckeClassCommonLevelAssembly`: at a place `p ∉ Ω` the spherical vector is translated to
a vector fixed by an arbitrary compact subgroup of `G'(E_p)`, and
`Langlands.Global.exists_commonLevel` combines the places, using the density of vectors of finite
level (`Langlands.Global.mem_closure_finiteLevel`) and the irreducibility of the members.

## Implementation notes

As in `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`, the unit group
scheme `FiniteAlgebraUnits.groupScheme` is made locally irreducible (`attribute [local irreducible]`,
with `set_option allowUnsafeReducibility true`), and the instances it needs are restored as the
local instances `divisionLevelReductionUnitsIsAffine` and `divisionLevelReductionUnitsSmooth`, from
`FiniteAlgebraUnits.groupScheme_isAffine` and `FiniteAlgebraUnits.groupScheme_smooth`. The
auxiliary theorem `exists_commonLevel_of_placeLevelStatement` takes the data as explicit binders,
which keeps elaboration fast.

## Provenance

The decomposition follows the Markdown of `DivisionHeckeClassCommonLevelStatement`: its steps
1–6 bound the levels at the places of `Ω` uniformly over the Hecke class, which is the premise,
and its step 7 assembles them with the unramified components outside `Ω` into one level in
`G'(𝔸_{E,f})`, which `commonLevel_of_placeLevels` carries out without the restricted tensor
factorization. The module uses no literature assertion beyond the premise and the Library
results named above.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.d–e, printed pp. 79–81, with the Corollary on p. 81.
