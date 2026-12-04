# The group of a split chart over an extension of `ℚ_p`

Let `E` be a totally real field, `K` a totally complex quadratic extension
of `E`, `A` a central simple `K`-algebra with an involution `σ` of the second
kind, and `c : UnramifiedChart σ (rationalPrimePlace p) n` an unramified
chart above a rational prime `p`. Its chart `chartEquiv c.charts` identifies
`ℚ_p ⊗[ℚ] A` with `Π_{w | p} M_n(K_w)`. The module
`KottwitzSplitChartPoints` uses it to show that, when every place of `E`
above `p` splits in `K` (`IsSplitAbovePrime E K p`), the group of the chart
over `ℚ_p` is `Π_{w upper} GL_n(K_w) × ℚ_p^×`.

This module carries both constructions over to a commutative `ℚ_p`-algebra
`S` (in its applications, an unramified extension `L` of `ℚ_p`). It proves

  `S ⊗[ℚ] A ≃ Π_{w | p} M_n(K_w ⊗[ℚ_p] S)` and, at a split prime,
  `G(S) ≅ Π_{w upper} GL_n(K_w ⊗[ℚ_p] S) × S^×`,

both natural in `S`. Both are the scalar extensions along `ℚ_p → S` of the
corresponding statements over `ℚ_p`. The module derives them from the chart
and cites no source.

## Matrix coefficients

`tensorMatrixEquiv k D R : R ⊗[k] M_m(D) ≃ₐ[k] M_m(R ⊗[k] D)` moves a
commutative scalar extension inside a matrix algebra. It is Mathlib's
`matrixEquivTensor` followed by associativity of the tensor product.
`tensorMatrixEquiv_tmul` gives its entries: `(r ⊗ M)_{ij} = r ⊗ M_{ij}`.
It is first checked on matrix units (`tensorMatrixEquiv_tmul_single`) and
then extended by linearity.

## The chart over `S`

- `chartAlgEquiv c` is the chart `chartEquiv c.charts` as an isomorphism
  of `ℚ_p`-algebras. `ℚ_p` acts on each factor `M_n(K_w)` through the
  completion embedding `ℚ_p → K_w`.
- `extensionTowerEquiv S : S ⊗[ℚ] A ≃ₐ[S] S ⊗[ℚ_p] (ℚ_p ⊗[ℚ] A)` is
  Mathlib's cancellation of base change in a tower (`cancelBaseChange`).
- `ExtensionMatrixProduct n p S` is `Π_{w | p} M_n(K_w ⊗[ℚ_p] S)`.
- `extensionChart c S : S ⊗[ℚ] A ≃+* ExtensionMatrixProduct n p S` is the
  composite of `extensionTowerEquiv`, the chart on the right tensor factor,
  distribution of `S ⊗[ℚ_p] -` over the finite product
  (`Algebra.TensorProduct.piRight`), `tensorMatrixEquiv` at each place, and
  the swap `S ⊗ K_w ≅ K_w ⊗ S` on entries.
- `extensionChart_tmul`: on a pure tensor,
  `extensionChart c S (s ⊗ a)_w = c(1 ⊗ a)_w ⊗ s` entrywise.
- `extensionChart_changeCoefficients`: the chart is natural in `S`. For a
  `ℚ_p`-algebra map `f : S → T`, coefficient change along `f` on the
  algebra side becomes `id ⊗ f` on the entries.
- `extensionChart_baseChange`: on the image of `ℚ_p ⊗[ℚ] A`, the chart
  over `S` is the chart over `ℚ_p` followed by `k ↦ k ⊗ 1` on entries.

## Indicators in a product of rings

For a predicate `P` on the index set of a product `Π_i R_i`:
`piIndicator P R` is the central idempotent that is `1` on the factors
satisfying `P` and `0` elsewhere. `piExtend P R` extends a family from
`{i // P i}` by zero, and `piRestrict P R` (a ring homomorphism) restricts
to those factors. The lemmas `piExtend_mul`, `piRestrict_piExtend`,
`piExtend_piRestrict` (the other composite is multiplication by the
indicator), `piIndicator_mul_self` and `piIndicator_mul_comm` are the
identities a central exchange splitting needs. They are the general forms
of the `upperIndicator`, `upperExtend` and `upperRestrict` lemmas of
`KottwitzSplitChartPoints`.

## The splitting over `S` at a split prime

- `UpperExtensionMatrices E K n p S` is
  `Π_{w upper} M_n(K_w ⊗[ℚ_p] S)`. As in `KottwitzSplitChartPoints`, the
  upper places (`IsUpperPlace E w`) contain one place from each conjugate
  pair `{w, w̄}`.
- `extensionChart_upperIdempotent`: the chart over `S` sends the scalar
  extension of `(chartEquiv c.charts)⁻¹(upperIndicator E)` to the
  indicator of the upper places. This follows from
  `extensionChart_baseChange`.
- `extensionSplitting c S h` is an
  `AlgebraInvolution.CentralExchangeSplitting` of the involution
  `σ.rationalInvolution.baseChange S` with quotient
  `UpperExtensionMatrices E K n p S`. Its idempotent is the scalar
  extension of the idempotent of `chartSplitting c h`. It is idempotent and
  central because its chart image is an indicator. The involution sends it
  to `1 - e` because coefficient change commutes with the involution
  (`AlgebraInvolution.changeCoefficients_involution`) and the statement
  over `ℚ_p` holds. The projection is restriction to the upper places after
  the chart, and the section is extension by zero.
- `extensionPointsEquiv c S h : σ.rationalInvolution.Points S ≃*
  (UpperExtensionMatrices E K n p S)ˣ × Sˣ` is
  `CentralExchangeSplitting.similitudesEquiv` of this splitting. A
  similitude goes to its chart components at the upper places and to its
  multiplier (`extensionPointsEquiv_fst_val`, `extensionPointsEquiv_snd`;
  both hold by definition).
- `extensionPointsEquiv_pointsMap_fst` and
  `extensionPointsEquiv_pointsMap_snd`: for a `ℚ_p`-algebra map
  `f : S → T`, the map of points `σ.rationalInvolution.pointsMap f` acts by
  `id ⊗ f` entrywise on the upper components and by `f` on the multiplier.
  In particular, for `S = L` and `f` the Frobenius of `L`, the Frobenius
  twist of the extension group acts entrywise on each factor
  `GL_n(K_w ⊗[ℚ_p] L)`. `KottwitzSplitChartNormFibre` uses this.
