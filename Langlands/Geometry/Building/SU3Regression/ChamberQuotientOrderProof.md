# The orders of the chamber quotients of the quasi-split `SU_3`

Module `Langlands.Geometry.Building.SU3Regression.ChamberQuotientOrderProof`, namespace
`Langlands.Geometry.Building`.

## Content

`su3ChamberQuotientOrder : SU3ChamberQuotientOrderStatement.{u}` proves the statement of the
module `Langlands.Geometry.Building.SU3Regression.DepthZeroStatements`. Let `F` be a
nonarchimedean local field with `q = #𝓀[F]`, `E/F` a separable quadratic extension, and `D` a
KP building datum of the quasi-split `SU_3`, `HermitianRoot.SchemeModel.groupScheme F E H w hw`,
satisfying the group axioms. Then for every chamber `C` of its building:

- `Nat.card (D.reductiveQuotientPoints C) = q ^ 2 - 1` if `E/F` is unramified
  (`IsUnramifiedLocalQuadratic F E`);
- `Nat.card (D.reductiveQuotientPoints C) = q - 1` if `E/F` is ramified
  (`IsRamifiedLocalQuadratic F E`).

### Mathematical origin

KP (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*) §3.2(a), (c): the reductive quotient
at a chamber is the torus `R_{𝔣_E/𝔣} 𝔾_m`, whose group of points is `𝔣_E^×`, of order
`q² − 1` or `q − 1`. The proof below gets these numbers for an arbitrary datum satisfying the
group axioms, through the index `[Z(F)^0 : Z(F)^0 ∩ N]` and the identification `Z(F) ≅ Eˣ`.

## Proof

Fix `F`, `E`, `H`, `w`, `hw`, `D` and `hD : D.SatisfiesGroupAxioms`. Let `p = ringChar 𝓀[F]`,
a prime (`CharP.char_is_prime`) with `(p : 𝓀[F]) = 0` (`ringChar.Nat.cast_ringChar`).

1. **`Z(F) ≅ Eˣ`.** `exists_centralizerZero_eq_comap_normIntegerUnits`, applied to
   `D.base.toValuationBuildingData` and `D.base.zeroDatum` (module
   `Langlands.Geometry.Building.SU3Regression.CentralizerUnits`), gives
   `φ : Z(F) ≃* Eˣ` with `D.base.centralizerZero = (normIntegerUnits F E).comap φ`.
2. **Each chamber.** For a chamber `C`,
   `exists_card_reductiveQuotientPoints_chamber_eq_relIndex_of_noTorsion` (module
   `Langlands.Geometry.Building.DepthZero.ChamberCentralizerIndex`) gives `N ≤ Z(F)` with
   `#Ḡ_C(𝓀) = N.relIndex Z(F)^0`, this index prime to `p`, and no nontrivial element of `N` of
   order prime to `p`. Transport `N` along `φ`:
   - `N.relIndex Z(F)^0 = (N.map φ).relIndex (normIntegerUnits F E)`, by
     `Subgroup.relIndex_map_map_of_injective` and
     `Subgroup.map_comap_eq_self_of_surjective`;
   - `N.map φ` has no nontrivial element of order prime to `p`, because `φ` is injective.
3. **The index.** `relIndex_normIntegerUnits_of_noTorsion` (module
   `Langlands.ClassFieldTheory.Local.QuadraticUnitsIndex`) for `H = N.map φ` gives `q ^ 2 - 1`
   when `v_F(N_{E/F}(z))` is even for every `z ∈ Eˣ`, and `q - 1` when it is odd for some `z`.
   These are `IsUnramifiedLocalQuadratic F E` and `IsRamifiedLocalQuadratic F E`, which are
   written with `Plancherel.fieldOrderUnits`; `fieldOrderUnits_toAdd_eq_normalizedUnitOrder`
   converts them.

The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
