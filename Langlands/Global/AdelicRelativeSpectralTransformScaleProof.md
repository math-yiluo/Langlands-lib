# The spectral transform for arbitrary coordinates

`Langlands.Global.relativeSpectralTransformScale` proves
`Langlands.Global.RelativeSpectralTransformScaleStatement` (module
`Langlands.Global.AdelicRelativeSpectralTransformStatement`). This is the form of Getz–Hahn
2024, §10.5, (10.22)–(10.24) and Theorem 10.5.1 (Arthur 2005, Theorem 7.2(b)) for arbitrary
coordinates `e i` of `𝔞_{P i}^*` and the standard measure `dλ = spectralMeasure (m i)` on the
relative parameters, up to a positive constant.

Let `(P i)_{i ∈ I}` be a finite family of pairwise associate standard parabolics with all the
data of the statement: coordinates `e i` of `𝔞_{P i}^*`, weights `β i`, coordinates `er i` of
`(𝔞_{M i}^G)^*`, measure-preserving coordinate forms `τ i i' t` of the Weyl maps,
the Weyl row counts `n_i = ∑ i', |Ω(P i, P i')|` (`nP i` in Lean), and imaginary intertwining
operators `Mop`. Write `d_i = dim_ℝ 𝔞_{P i}^*` for the dimension of the domain of the chart
`e i` (`n i` in Lean); `d_i` and `n_i` differ in general. No compatibility between `e i` and
`er i` is assumed, and the measure on the relative parameters is `(n_i⁻¹ · 1) dλ`. Then there
are `κ_s > 0` and a linear isometry `Ē` from the Weyl-compatible families into `L²([G])` such
that the smooth compactly supported families span a dense subspace, `κ_s Ē` sends a smooth
compactly supported family to the class of
`y ↦ ∑ i, n_i⁻¹ ∫ ∑ j, c i j(λ) E_{ij}(i er_i(λ))(y) dλ` for all Eisenstein continuations
`E_{ij}`, and the range of `Ē` is `parabolicSpectrum` of each `P i`. (The statement calls
`κ_s` simply `κ`; below `κ` denotes the Haar density of `A_G`, from which `κ_s` is computed.)

## Proof

The proof reduces to `Langlands.Global.relativeSpectralTransform`, which proves
`RelativeSpectralTransformStatement`, applied to rescaled coordinates. Its conclusion is moved
back along the identity on functions, and the change of the inner product is computed with the
Weyl symmetry of the relative transform.

### Rescaled coordinates

Let `eG = ambientParameterChart hG` and let `κ ≠ 0` be the density of the Haar measure of
`A_G` in these coordinates (`exists_isSplitCentreChart`). For each `i` the linear isomorphism
`Θ_i(y, z) = (e i)⁻¹(er i y + p_i^*(eG z))` is built from `relativeAmbientParameterEquiv`. By
`exists_measurePreserving_inv_smul` (module `AdelicRelativeSpectralTransformScaleCharts`) there
is `a_i > 0` such that `a_i⁻¹ Θ_i` preserves Lebesgue measure. Then:

- `e' i = smulChart (e i) _`, i.e. `x ↦ e i (a_i x)`, satisfies
  `IsRelativeParameterChart (p i) eG (er i) (e' i)`, because
  `(e' i)⁻¹(er i y + p_i^*(eG z)) = a_i⁻¹ Θ_i(y, z)`.
- `β' i = scaledWeight (β i) a_i`, i.e. `x ↦ a_i^{-d_i} β i (a_i⁻¹ x)`, is again an admissible
  weight (`scaledWeight_spec`; `a_i^{d_i}` is the Jacobian of `x ↦ a_i x` on `ℝ^{d_i}`).
- `inducedL2Measure .. (e' i) (β' i) = a_i^{-d_i} inducedL2Measure .. (e i) (β i)`
  (`inducedL2Measure_smul`). The identity on functions gives mutually inverse maps
  `J i : H_{P i}(e i, β i) → H_{P i}(e' i, β' i)` and `J' i` back (`inducedHilbertRescale`,
  `inducedHilbertRescale_inv`), and `J i` multiplies inner products by
  `s_i = a_i^{-d_i} > 0`.
- `Mop' i i' t x = J i' ∘ Mop i i' t (a_i x) ∘ J' i` are imaginary intertwining operators for
  the new data (`IsImaginaryIntertwiningOperator.transport`, with `e' i x = e i (a_i x)`). They
  satisfy `Mop' i i' t ((e' i)⁻¹ v) ∘ J i = J i' ∘ Mop i i' t ((e i)⁻¹ v)`, because
  `a_i (e' i)⁻¹ v = (e i)⁻¹ v`.

All hypotheses of `RelativeSpectralTransformStatement` hold for `(e', β', eG, κ, Mop')`.

### Moving the conclusion back

`relativeSpectralTransformScale_of_transport` takes such data, with the maps `J`, `J'` and the
relation between `Mop` and `Mop'`, and proves the conclusion of the scale statement for
`(e, β, Mop)`. Let `Ē'` be the isometry given by `relativeSpectralTransform` for the new data.
The measures on the relative parameters are `(n_i⁻¹ κ) dλ` there and `(n_i⁻¹ · 1) dλ` here.

- `D = relativeFamilyTransport J`, `(F_i) ↦ (J i ∘ F_i)`, maps the families for the old data
  to the families for the new data, and transport along `J'` inverts it (module
  `AdelicRelativeSpectralTransformScaleFamilies`). Both maps preserve Weyl compatibility. Since
  `J i` and `J' i` are the identity on functions and the two induced measures are positive
  multiples of each other (so they have the same null sets), `D` maps smooth compactly
  supported families to smooth compactly supported families with the same coefficients and
  vectors, and so does its inverse.
- Components: `⟪D Φ₁ i, D Φ₂ i⟫ = κ s_i ⟪Φ₁ i, Φ₂ i⟫` (`inner_relativeFamilyTransport`).
- Weyl symmetry (`inner_apply_eq_card_div_mul_inner`, from
  `integral_relativeTransformSum_eq_single` of module
  `AdelicRelativeSpectralTransformWeylSymmetry` and `relativeTransformSum_gram`): for smooth
  compactly supported Weyl-compatible families of the new data and every `i`,
  `⟪Ψ₁ i, Ψ₂ i⟫ = (|Ω(P i, P i)| / n_i) ⟪Ψ₁, Ψ₂⟫`.
- Hence for smooth compactly supported Weyl-compatible `Φ₁, Φ₂`,
  `⟪Φ₁, Φ₂⟫ = ∑ i, ⟪Φ₁ i, Φ₂ i⟫ = σ ⟪D Φ₁, D Φ₂⟫` for a constant `σ > 0` independent of
  `Φ₁, Φ₂` (`exists_pos_sum_eq_mul`). If `I` is nonempty,
  `σ = ∑ i, (|Ω(P i, P i)| / n_i) / (κ s_i)`, a sum of positive terms. If `I` is empty, both
  inner products are empty sums, hence `0`, and `σ = 1`.

`exists_linearIsometry_comp_transport` then shows the following. The smooth compactly supported
families span a dense subspace, by `topologicalClosure_span_eq_top_of_leftInverse` applied to
the inverse of `D`. `√σ D` preserves inner products on this dense subspace, hence everywhere
(`ContinuousLinearMap.ext_on`, twice). So `√σ D` is a surjective isometry between the
Weyl-compatible families, and `Ē = Ē' ∘ √σ D` is an isometry with the same range as `Ē'`,
which is `parabolicSpectrum` of each `P i`.

For a smooth compactly supported `Φ`, `Ē' (D Φ)` is the class of
`∑ i, n_i⁻¹ ∫ ∑ j, c i j E_{ij} d(κ λ) = κ ∑ i, n_i⁻¹ ∫ ∑ j, c i j E_{ij} dλ`
(`integral_smul_measure`), and `Ē Φ = √σ Ē' (D Φ)`. Hence the constant `κ_s = (√σ κ)⁻¹ > 0`
satisfies the transform clause.

## Auxiliary statements

- `exists_linearIsometry_comp_transport` (section `Assembly`): the Hilbert-space assembly above,
  for subspaces `S ⊆ H`, `S' ⊆ H'`, an isometry `Ē' : S' → Y`, mutually inverse continuous
  linear maps `D`, `Dinv` preserving `S`, `S'`, and properties `Sm`, `Sm'` of vectors with `Dinv`
  mapping `Sm'` into `Sm`.
- `exists_pos_sum_eq_mul`: for `q_i, t_i > 0` there is `σ > 0` such that `b_i = t_i a_i` and
  `b_i = q_i Z` for all `i`, where `Z = ∑ i, b_i`, give `∑ i, a_i = σ Z`. For nonempty `I`,
  `σ = ∑ i, q_i / t_i`. For empty `I` both sums vanish and `σ = 1`.
