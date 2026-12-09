# Compatible coordinates for the spectral transform on `[G]`

`Langlands.Global.relativeSpectralChartExistence` proves
`Langlands.Global.RelativeSpectralChartExistenceStatement` (module
`Langlands.Global.AdelicRelativeSpectralTransformStatement`). Take a connected reductive group
`G` over a number field `F`, a finite family `P i = M i U i` of presented standard parabolics
above a minimal parabolic `p₀`, with Levi projections `π i`, and enumerations
`t ↦ (w i i' t, cw i i' t)` of the Weyl sets `Ω(P i, P i')`. Then there are

- coordinates `eG` of `𝔞_G^* = X^*(G) ⊗ ℝ` and `κ ≠ 0` with `IsSplitCentreChart hG eG κ`: the map
  sending `a ∈ A_G` to the coordinates of `H_G(a)` dual to `eG` carries the Haar measure
  `positiveCentreHaarMeasure` of `A_G` to `κ` times Lebesgue measure;
- coordinates `er i` of `(𝔞_{M i}^G)^*` (`relativeParameterSpace (p i)`) and `e i` of
  `𝔞_{P i}^*` with `IsRelativeParameterChart (p i) eG (er i) (e i)`: the map
  `(y, z) ↦ (e i)⁻¹ (er i y + p^*(eG z))` preserves Lebesgue measure;
- maps `τ i i' t` with `er i' (τ i i' t y) = w(er i y)`, where `w` is the real Weyl map
  `realWeylParameter` of `(w i i' t, cw i i' t)`, that preserve Lebesgue measure.

So the coordinate hypotheses of `RelativeSpectralTransformStatement` can be met for every such
family. This is the linear algebra behind the measures `dλ` on `i𝔞_P^*` and `i(𝔞_M^G)^*` in
Arthur 2005, §7, and Getz–Hahn 2024, §10.5: the measure on `i𝔞_P^*` is a product of a measure on
`i(𝔞_M^G)^*` and the measure on `i𝔞_G^*` dual to the Haar measure of `A_G`, and the Weyl maps
between associate parabolics preserve it.

## Proof

### The chart of `𝔞_G^*`

For any basis `e` of `𝔞_G^*`, `splitCentreDualCoordinates e` is the continuous linear
equivalence `Hom(X^*(G), ℝ) ≃ ℝⁿ` given by `parameterCoordinates` (its bijectivity is
`InducedInnerProductSesquilinear.coordinateMap_injective` and
`InducedInnerProductGram.coordinateMap_surjective`). Composed with the homeomorphism
`positiveCentreLogEquiv` of `A_G` onto `Hom(X^*(G), ℝ)`, it gives the homeomorphism
`splitCentreCoordinates hG e : A_G ≃ₜ ℝⁿ`, `a ↦ parameterCoordinates e (H_G(a))`
(`splitCentreCoordinates_apply`). It turns products into sums (`splitCentreCoordinates_mul`, from
`characterLog_mul`). So `InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul` makes the image
of `positiveCentreHaarMeasure` an additive Haar measure on `ℝⁿ`. By uniqueness of Haar measure
(`Measure.isAddLeftInvariant_eq_smul`) it equals `κ • volume` with
`κ = addHaarScalarFactor`, which is positive (`exists_isSplitCentreChart`). The main proof applies
this to `eG = ambientParameterChart hG`.

### The relative charts

The relation `i ~ j` iff `Ω(P i, P j)` is nonempty (`Nonempty (T i j)`) is an equivalence on the
index set. Reflexivity is `nonempty_self`, symmetry follows from `card_swap`
(`|Ω(P i, P j)| = |Ω(P j, P i)|`), and transitivity from `comp_mem_weylParameterSet_left` with the
surjectivity of the enumerations. Fix a representative `rep i` of each class and an element
`t₀ i` of `Ω(P (rep i), P i)`.

`exists_relativeWeylParameter_linearEquiv` restricts each real Weyl map to a linear equivalence
`WE i i' t : (𝔞_{M i}^G)^* ≃ (𝔞_{M i'}^G)^*`. Take any basis `er₀ j` of the finite-dimensional
space `(𝔞_{M j}^G)^*` and put

- `er i = WE (rep i) i (t₀ i) ∘ er₀ (rep i)`, the basis of the representative transported to `P i`;
- `e i = relativeAmbientParameterEquiv (r i) hG ∘ (er i × eG) ∘ (spectralCoordinateProduct)⁻¹`,
  the concatenation of the coordinates `er i` of `(𝔞_{M i}^G)^*` and `eG` of `p^*(𝔞_G^*)`
  through the decomposition `𝔞_P^* = (𝔞_M^G)^* ⊕ p^*(𝔞_G^*)` of
  `relativeAmbientParameterEquiv`;
- `τ i i' t = (er i')⁻¹ ∘ WE i i' t ∘ er i`.

The map of `IsRelativeParameterChart` is then `spectralCoordinateProduct (m i) nG`, which preserves
Lebesgue measure (`measurePreserving_spectralCoordinateProduct_volume`). The identity
`er i' (τ i i' t y) = w(er i y)` holds by construction.

### The Weyl maps preserve Lebesgue measure

If `i ~ i'` then `rep i = rep i' = r₁`, and `τ i i' t` is conjugate by `er₀ r₁` to the self-map
`S = (WE r₁ i' (t₀ i'))⁻¹ ∘ WE i i' t ∘ WE r₁ i (t₀ i)` of `(𝔞_{M r₁}^G)^*`. The inverse of a
Weyl map is again a Weyl map (`AdelicGroupPoints.IsWeylConjugation.exists_symm`), Weyl
conjugations compose (`AdelicGroupPoints.IsWeylConjugation.comp`), and so do their real Weyl maps
(`realWeylParameter_comp_of_retraction`, together with `realWeylParameter_id`). So `S` is the real
Weyl map of a Weyl conjugation from `P r₁` to itself. By `exists_pow_realWeylParameter_eq_one` it
has finite order, hence so has the linear map `τ = er₀⁻¹ ∘ S ∘ er₀` of `ℝ^m`. Its determinant is a
real root of unity, so `|det τ| = 1`, and `Measure.map_linearMap_addHaar_eq_smul_addHaar` shows
that `τ` preserves Lebesgue measure (`measurePreserving_relativeSelfWeyl`).

## References

- J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §7.
- J. R. Getz and H. Hahn, *An introduction to automorphic representations with a view toward trace
  formulae*, GTM 300 (2024), §10.5.
