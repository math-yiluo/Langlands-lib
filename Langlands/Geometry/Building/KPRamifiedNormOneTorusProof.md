# Ramified norm-one tori and KP building data: proof of `KPRamifiedNormOneTorusStatement`

The theorem `Langlands.Geometry.Building.kpRamifiedNormOneTorus` proves exactly
`Langlands.Geometry.Building.KPRamifiedNormOneTorusStatement.{u}` of
`Langlands.Geometry.Building.KPTorusRegressionStatement`, at an arbitrary universe `u`. The
statement's Markdown records the sources (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*,
2023, and the corrections of 1 November 2024) and the meaning of every object. The proof adds no
premise and makes no assumption on the residue characteristic.

Let `E ⊆ SeparableClosure F` be a quadratic extension of the nonarchimedean local field `F` with
`¬ LocalGalois.Separable.ArithmeticUnramified F E`, and `T = WeilGm.normOne (CommRingCat.of F) E`.
The proof derives `Algebra.IsSeparable F E` from the separability of `SeparableClosure F` over
`F` (`Algebra.isSeparable_tower_bot_of_isSeparable`), so `T` is a torus
(`WeilGm.normOne_isTorus_of_finite_separable`) and connected reductive
(`IsTorus.isConnectedReductive_of_fieldSplitting`).

1. `T(F)^1 = T(F)`. The norm-one torus of a finite separable extension is anisotropic
   (`WeilGm.normOneAnisotropy`), and the Library's `IsAnisotropic.rationalCommonNormKernel_eq_top`
   gives `rationalCommonNormKernel T = ⊤` for an anisotropic connected reductive group.
2. `T(F)^0` has index `2`. This is
   `ParahoricBuildingData.normOne_centralizerZero_map_index_of_not_unramified` of
   `Langlands.Geometry.Building.KPNormOneKottwitzQuotient`, applied to `D.base`: by
   `Kottwitz.quotient` (KP Corollary 11.7.6) the index is the cardinality of `(π₁(T)_I)^Γ`, and
   for the ramified norm-one torus `π₁(T) = ℤ` with an inertia element acting by `-1`, so
   `(π₁(T)_I)^Γ = ℤ/2ℤ`. The axioms of `D` are not used.

## Provenance

This is an internal composition of the Library results named above. It follows the second
argument recorded in the statement's Markdown: KP §11.1 (Corollary 11.1.6 and Remark 11.1.7)
with `X_*(T) = ℤ` and inertia acting by `-1`, which gives `[T(F) : T(F)^0] = 2` in every residue
characteristic.
