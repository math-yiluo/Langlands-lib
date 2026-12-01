# Proper base change for derived complete integral complexes on qcqs schemes

Module `Langlands.Correspondence.Laumon.DerivedCompleteProperBaseChange`, namespace
`AlgebraicGeometry.ProEtale.CondensedRing`. The module is general: it is not specific to nearby
cycles or vanishing cycles.

## Statement

`isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers`. Let `ℓ` be a prime and `E` a
finite extension of `ℚ_ℓ` in `ℚ̄_ℓ` (`PadicAlgCl.FiniteIntermediateField ℓ`), with ring of
integers `𝒪_E` (`Profinite.padicIntegersRingObj ℓ E.1`). Let
```
X' --g'--> X
|          |
p'         p
v          v
Y' --g---> Y
```
be a cartesian square of schemes (`IsPullback g' p' p g`) with `p` proper and all four schemes
quasi-compact and quasi-separated (`CompactSpace`, `QuasiSeparatedSpace`). Let `R` be a complex
of `𝒪_{E,X}`-modules on the pro-étale site of `X` that is bounded below (`R.IsGE n`) and derived
complete (`ProEtale.derivedCompleteIntegers ℓ E X R`), and whose first derived reduction
`R ⊗ᴸ 𝔽_E` (`derivedReduction X ℓ E`) is of étale origin (`DerivedCategory.plusEtaleOrigin`).
Then the base change morphism `Lg^* Rp_* R ⟶ Rp'_* Lg'^* R` (weil-conjectures' `baseChangeMap`)
is an isomorphism.

## Proof

1. The first derived reduction of the base change morphism is isomorphic, as an arrow, to the
   base change morphism with coefficients `𝔽_E` at `R ⊗ᴸ 𝔽_E`
   (`nonempty_arrowIso_derivedReduction_map_exchangeRight`,
   `SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeResidueExchange`). The
   residue field `𝔽_E` is finite, so the latter is invertible by proper base change for torsion
   coefficients (`ProEtale.isIso_derivedBaseChangeMap_app_of_isProper`,
   `SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekBaseChange`). An arrow isomorphic
   to an isomorphism is one (`isIso_of_nonempty_arrowIso_map`).
2. Both sides of the base change morphism are derived complete: `Rp_*` and `Rp'_*` preserve
   derived completeness, and so do `Lg^*` and `Lg'^*` between quasi-compact quasi-separated
   schemes (`derivedCompleteIntegers_rightDerivedLowerStar_obj`,
   `derivedCompleteIntegers_leftDerivedUpperStar_obj`,
   `SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic`).
3. A morphism of derived complete complexes whose first derived reduction is invertible is
   invertible (`isIso_of_derivedCompleteIntegers_of_isIso_derivedReduction_map`, derived
   Nakayama, same module).

weil-conjectures has the same theorem for a proper `p` and maps `g`, `g'` whose derived
pullbacks preserve countable products
(`isIso_baseChangeMap_app_of_isProper_of_isDerivedAdicComplete`,
`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperComplete`). The theorem here instead
asks that the four schemes be quasi-compact and quasi-separated. Steps 1 and 3 follow that proof.
Step 2 is where the two versions differ.

## Elaboration

The module imports `Langlands.MathlibBase` and two modules of weil-conjectures. It gives the
weil-conjectures instance `HasDerivedCategory.ofIsGrothendieckAbelian` local priority 20000. With
the default priority, instance search does not find `R.IsGE n` for the derived category in the
statement. The comparison in step 1 is closed with weil-conjectures' tactic `exact_mod_proofs`
(`WeilConjectures.Tactic.ExactModProofs`), since the two elaborations differ only in instance
proofs.

## Provenance

This is the proper base change theorem for complete integral coefficients of weil-conjectures
(blueprint `proposition-proper-base-change-complete-integral`), at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`, stated for quasi-compact quasi-separated schemes.
`#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
