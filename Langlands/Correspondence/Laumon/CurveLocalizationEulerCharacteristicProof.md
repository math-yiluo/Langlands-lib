# Localization of ℓ-adic Euler characteristics on a smooth curve

`Langlands.Henniart.Laumon.curveLocalizationEulerCharacteristic` has type
`CurveLocalizationEulerCharacteristicStatement.{u}`.
[Statement and conventions](AdicEulerPoincareInputs.md)

Let `k : Type u` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, and
`X : Over (Spec (.of k))` a smooth integral curve (`[SmoothOfRelativeDimension 1 X.hom]
[LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]`). The
theorem proves all three clauses:

1. For a nonempty open `U`, only finitely many closed points (`X.left.finitePoints`) lie outside
   `U`, and `χ_c(X_k̄, ℚ̄_ℓ) = χ_c(U_k̄, ℚ̄_ℓ) + Σ_{z ∉ U} deg(z)`.
2. For an `ℓ`-adic sheaf `G` on `X` and a nonempty open `U`, the generic geometric stalks of
   `(U.ι)^*ᵃ[ℓ] G` and of `G` have the same dimension.
3. For a bounded constructible complex `K`, some nonempty open `U` has every `𝓗^i K` lisse on
   it. For every such `U`,
   `χ_c(X_k̄, K) = Σ_i (-1)^i χ_c(X_k̄, j_! j^* 𝓗^i K) + Σ_{z ∉ U} deg(z) · r_z(K)`.

Here `𝓗^i K` is `curveCohomologySheaf ℓ X.left K i`, and `r_z(K)` is `stalkRank k ℓ X K z`. By its
definition in [`EulerPoincare`](EulerPoincare.md), `r_z(K) = Σ_i (-1)^i dim_E (𝓗^i(R K))_z̄`,
where `E = PadicAlgCl ℓ`, `R K = (weilRealization k ℓ X).obj K` is the Weil realization of `K`,
and `𝓗^i(R K)` is the `i`-th cohomology sheaf of the Weil complex `R K`.

## Route

The module imports the statement module, `LocalTermsBounds`, and the three supporting modules
[`WeilCompactEuler`](WeilCompactEuler.md), [`WeilOpenClosedEuler`](WeilOpenClosedEuler.md)
and [`WeilRealizationEulerCharacteristic`](WeilRealizationEulerCharacteristic.md). By definition,
`compactEulerCharacteristic k ℓ X K` is the compact-support Euler characteristic of the Weil
realization `R K`. The proof works with Weil complexes throughout and returns to `ℓ`-adic
complexes only objectwise.

- **Localization.** Let `U` be a nonempty open. `compactEulerCharacteristic_eq_upperStar_add_finsum`
  proves `χ_c(X_k̄, K) = χ_c(U_k̄, (R K)|_U) + Σ_{z ∉ U} deg(z) · r_z(K)` for every `K`. The
  complement of `U` is finite (`finite_compl_of_smoothOfRelativeDimension_one`, from
  `LocalTermsBounds`). The formula is then
  `WeilComplex.compactEulerCharacteristic_eq_add_finsum_compl` for the open immersion
  `U ↪ X`, applied to the Weil complex `R K`. Its stalk term
  `Σ_i (-1)^i dim_E (𝓗^i(R K))_z̄` is `stalkRank k ℓ X K z` by definition, so this step is
  `rfl`.
- **Third clause.** `exists_isAdicLisseSheaf_curveCohomologySheaf` (from `LocalTermsBounds`;
  `X.left` is a Noetherian space because it is of finite type and quasi-compact over `k`) gives
  the open. For an open `U` on which every `𝓗^i K` is lisse,
  `compactEulerCharacteristic_upperStar_eq_finsum_zeroExtendedLisse` proves
  `χ_c(U_k̄, (R K)|_U) = Σ_i (-1)^i χ_c(X_k̄, j_! j^* 𝓗^i K)`. The proof uses dévissage
  (`WeilComplex.compactEulerCharacteristic_eq_finsum_homologySheaf`) on `(R K)|_U`. The `i`-th
  cohomology sheaf of `(R K)|_U`, in degree `0`, is the Weil realization of the lisse sheaf
  `j^* 𝓗^i K` (`weilRealizationLisseComplexIso`). Extension by zero does not change `χ_c`
  (`compactEulerCharacteristic_openOverLowerShriek`).
- **First clause.** The finiteness is that of the complement, transported to
  `X.left.finitePoints` along `Subtype.val`. The formula is localization for `K = 𝟙`, combined
  with two facts:
  - `compactEulerCharacteristic_upperStar_unit`: `(R 𝟙)|_U` and `R_U 𝟙` are both isomorphic to
    the constant Weil sheaf on `U` placed in degree `0`, so
    `χ_c(U_k̄, (R 𝟙)|_U) = χ_c(U_k̄, ℚ̄_ℓ)`. The isomorphisms are
    `WeilComplex.finiteBaseNativeDescentUnitIso` on `X` and on `U`,
    `WeilSheaf.upperStarToComplexIso` and `WeilSheaf.upperStarAdicConstantIso`.
  - `stalkRank_unit`: `r_z(𝟙) = 1` at every closed point `z`. `R 𝟙` is the constant Weil sheaf
    `WeilSheaf.adicConstant` in degree `0`, its cohomology sheaves vanish outside degree `0`
    (`WeilComplex.isZero_homologySheaf_singleComplex`), and its geometric stalks are
    one-dimensional (`WeilSheaf.finrank_stalkAt_adicConstant`, from
    `WeilConjectures.ZetaFunction.TraceFormula`).
- **Second clause.** `finrank_genericStalk_upperStar` gives the equality of dimensions. It
  follows from an isomorphism `genericStalkUpperStarIso : (G|_U)_η̄ ≅ G_η̄`, built in three steps:
  - `functionFieldOpenIso U`: the stalk map of `U.ι` at the generic point of `U` identifies the
    function fields of `X` and of `U`. It extends to their algebraic closures
    (`algebraicClosureFunctionFieldOpenEquiv`, through `IsAlgClosure.equivOfEquiv`) and gives an
    isomorphism `genericGeometricPointOpenIso` of spectra.
  - `genericGeometricPoint_comp_ι`: the generic geometric point of `U` followed by `U.ι` equals
    `genericGeometricPointOpenIso U` followed by the generic geometric point of `X`. The proof
    reduces, through `Scheme.SpecMap_stalkMap_fromSpecStalk` and
    `Scheme.SpecMap_stalkSpecializes_fromSpecStalk`, to the compatibility
    `IsAlgClosure.equivOfEquiv_algebraMap`.
  - The stalk of `G|_U` is then `Γ` of the pullback of `G` along that composite. By
    `ProEtale.upperStarComp` it is `Γ` of a pullback along an isomorphism of `G_η̄`, and
    `ProEtale.globalSectionsUpperStarIso` shows that `Γ` is unchanged by such a pullback.

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as the statement module does.

## Comparison with the literature

The statement page derives the third clause from the open–closed exact sequences of the
cohomology sheaves `𝓗^i K` on `X`. Summing them over `i` gives the stalk term
`Σ_z deg(z) · Σ_i (-1)^i dim (𝓗^i K)_z̄`. Identifying this with `stalkRank` would require
comparing the geometric stalks of the `ℓ`-adic sheaves `𝓗^i K` with those of the cohomology
sheaves `𝓗^i(R K)` of the Weil realization. The Lean proof avoids that comparison: it splits
`R K` itself along `U` and its complement once. The stalk term produced is then
`Σ_i (-1)^i dim_E (𝓗^i(R K))_z̄`, which is `r_z(K)` by the definition of `stalkRank`. Dévissage
is applied only to the restriction `(R K)|_U`, where the cohomology sheaves are identified with
the Weil realizations of the lisse sheaves `j^* 𝓗^i K` (`weilRealizationLisseComplexIso`). The
proof never compares the triangulated structures of the `ℓ`-adic and Weil categories: every
comparison is an isomorphism of individual objects.

## Sources

- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`: §3, printed
  p. 133, the exact sequence of cohomology relative to a closed subset, of which the open–closed
  triangle for compact supports used here is the compact-support analogue; §4, printed p. 136,
  the additivity of both sides of the formula and the case of sheaves concentrated at finitely
  many points.
- Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`: (2.2.1), printed p. 155.
  This passage defines the local integers `r(K)`, `r_x(K)`, `s_x(K)` and `a_x(K)` of a complex by
  additivity. The stalk term `r_z(K)` is the second of these. The Euler characteristic `χ_c` is
  not defined there: it is the alternating sum of the dimensions of the compactly supported
  cohomology groups.

## Axioms

`#print axioms Langlands.Henniart.Laumon.curveLocalizationEulerCharacteristic` reports
`propext`, `Classical.choice` and `Quot.sound`. The theorem has the single universe parameter
`u`.
