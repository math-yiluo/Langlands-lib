# Weil sheaf data from a lisse ℓ-adic sheaf realizing a lisse reduction system

`weilSheafDataOfLattice` proves `LambdaAdicWeilSheaf.WeilSheafDataOfLatticeStatement`. The
setting is a separated scheme `X₀` of finite type over a finite field `k`, its geometric fibre
`X̄` over `k̄ = AlgebraicClosure k`, and comparison data `D` for a coefficient presentation. Let
`L` be a lisse reduction system on `X₀` and `S = L ⋙ p^*` its pullback to `X̄`
(`fibreSystem`). Let `F₀` be a lisse ℓ-adic sheaf on `X̄` with constructible condensed module,
and `e` an isomorphism from the realization of `S` to `F₀` placed in degree zero
(`adicDerivedCarrier`). The theorem gives Weil sheaf data `WeilSheafData X₀ D L`:
* a Weil sheaf with carrier `F₀`;
* `e` as the field `iso`;
* the field `frobenius`: for every `j > 0` and every lift `Fj` of the `j`-th Frobenius power,
  the realized Frobenius structure of `S` corresponds under `e` to the Weil structure
  `derivedFrobeniusIso` of the derived carrier.

Following Deligne (*La conjecture de Weil II*, 1.1.14), the Weil structure is the realized
Frobenius correspondence of `S` for `j = 1`. The field `frobenius` for higher powers expresses
its compatibility with composition.

## The Weil structure

- `fibreFrobeniusLift k X₀ j` is the `j`-th power `Φʲ` of the scheme Frobenius
  `Φ = Φ₀ × 𝟙` of `X̄`, a lift of the `j`-th power of the model Frobenius
  (`fibreFrobeniusLift_comp_proj`). By the Library's `fibreFrobeniusLift_left_eq` it is
  `F ≫ Frʲ` (`fibreFrobeniusLift_left_eq'`). Every lift of the form `F ≫ Frʲ` equals it
  (`eq_fibreFrobeniusLift`).
- `realizedFrobenius` is the realized Frobenius correspondence `Φ^* R ≅ R` of `S`. Here `R` is
  the realization of `S`, and the correspondence is `RealizationData.pullbackIso` followed by
  the realization of the Frobenius coefficient `fibreFrobeniusCoefficient` for `j = 1`. That
  coefficient is invertible (`isIso_fibreFrobeniusCoefficient`).
- `degreeZeroFrobenius` reads it on `F₀` in degree zero through `e` and `singlePullbackIso`.
  `moduleFrobenius` is the isomorphism `Φ^* E(F₀) ≅ E(F₀)` of condensed modules: the functor
  placing modules in degree zero is fully faithful.
- `condensedFrobenius` composes it with the Frobenius trivialization
  `fibreFrobeniusPullbackIso` (`Fr^* ≅ Φ^*`).
- `frobeniusStructure`: `Fr^* F₀ ≅ F₀` is the Weil structure. It is transported to the ℓ-adic
  model through `upperStarIsoLowerStarInv`, `adicLowerStarCompCondensedModIso`,
  `frobeniusPowOneComparison` and the equivalence of the two models
  (`trans_mapIso_trans_preimageIso`).
- `weilSheafOf` is the resulting Weil sheaf. `condensedFrobeniusPowIso_one_of` and
  `derivedFrobeniusIso_one_of` identify its condensed and derived Weil structures for `j = 1`
  with `condensedFrobenius` and `degreeZeroFrobenius`. `frobeniusCoherent_one_of` is the field
  `frobenius` for `j = 1`: every lift of the Frobenius of the form `F ≫ Fr` is the canonical
  lift, and both sides reduce to `realizedFrobenius`.

## Coherence with all powers

`FrobeniusCoherent j Fj hFj hFr` is the equation of the field `frobenius` at one lift.
`frobeniusCoherent_of_one` proves it for all `j > 0` by induction from `j = 1`. A lift of the
`(j + 1)`-st power of the form `F ≫ Fr^{j+1}` is the canonical lift
`fibreFrobeniusLift k X₀ 1 ≫ fibreFrobeniusLift k X₀ j`. `frobeniusCoherent_comp` then gives
the step from `Φ` and `Fj` to `Φ ≫ Fj`, by pasting three identities:

- `fibreFrobeniusCoefficient_comp`: the Frobenius coefficient of `S` for `Φ ≫ Fj` is the
  coefficient for `Fj` pulled back along `Φ`, followed by the coefficient for `Φ`. It follows
  from `EtaleFrobeniusCorrespondenceLefschetz.frobeniusCoefficient_comp`
  (module `EtaleAbsoluteFrobeniusAdditivity`) by whiskering with `L`
  (`associator_hom_whiskerLeft_pasting`).
- `pullbackCoefficient_comp`: the realized map of such a pasted coefficient is the pasting of the
  realized maps. It follows from `RealizationData.pullbackComp` and the naturality of
  `RealizationData.pullbackIso`.
- `derivedFrobeniusIso_comp`: the derived Weil structure for `Φ ≫ Fj` is the pasting of those for
  `Φ` and `Fj` along `boundedConstructibleUpperStarComp`. This is `derivedFrobeniusIso_comp_hom`
  of the module `LambdaAdicWeilSheafCocycle`.

With the naturality of `boundedConstructibleUpperStarComp`, these turn the equations for `Φ` and
`Fj` into the equation for `Φ ≫ Fj`.
