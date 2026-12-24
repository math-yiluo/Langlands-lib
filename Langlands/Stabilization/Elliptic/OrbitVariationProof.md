# The orbit criterion for the variation of the first obstruction

`orbitVariation_of_cocenterApproximation` derives
`Langlands.Stabilization.Elliptic.OrbitVariationStatement` from
`Langlands.Stabilization.Elliptic.CocenterApproximationStatement`. This is the orbit criterion
in the proof of Theorem 6.6 of Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), §6.4: if `γ` has first class `y`, then the first classes `y'` of the
adelic conjugates `k γ k⁻¹` are exactly those for which `y'/y` is a torus variation
(`IsTorusVariation`).

- Forward direction: `RegularDatum.isTorusVariation_of_hasFirstClass` (module
  `OrbitVariationForward`).
- Converse: `OrbitVariationConverse.hasFirstClass_conj_of_isTorusVariation` (module
  `OrbitVariationConverse`). Its hypothesis `ConjugatesByDiscrepancy r`, the discrepancy
  relation on points over `F̄ ⊗_F 𝔸_F`, is discharged by `RegularDatum.conjugate_adelicIso`
  (module `GeometricAdeleGalois`), using that `G` is connected reductive.

Neither direction uses the hypothesis that the adelic class of `γ` lies over the stable class
of `γ₀`.

`orbitVariation_of_adelicCocenterFactorization` derives the same statement from
`Langlands.Global.AdelicCocenterFactorizationStatement`, the factorization
$C(\mathbb A) = C(F)\cdot q(G(\mathbb A))$ of the adelic points of the cocenter, through
`cocenterApproximation_of_adelicCocenterFactorization` (module
`CocenterApproximationReduction`).

The main theorem `orbitVariation : OrbitVariationStatement` applies
`orbitVariation_of_adelicCocenterFactorization` to `Langlands.Global.adelicCocenterFactorization`
(module `Langlands.Global.AdelicCocenterFactorizationProof`), which proves the adelic
factorization of the cocenter for connected reductive groups over number fields with simply
connected derived subgroup. So `orbitVariation` proves `OrbitVariationStatement` itself, with
no hypotheses beyond those inside the statement.
