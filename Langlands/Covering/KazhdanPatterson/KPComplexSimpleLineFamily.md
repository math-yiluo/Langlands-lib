# Flat families through a vector, and the intertwined vector

Module `Langlands.Covering.KazhdanPatterson.KPComplexSimpleLineFamily`, namespace
`Langlands.KazhdanPatterson.SimpleLineFamily`.

The functional equation of the Jacquet integral of `GL_r(ℂ)` for a simple reflection
(Kazhdan–Patterson, *Metaplectic forms*, Theorem I.6.6) compares the Jacquet integral of a flat
family with the Jacquet integral of the intertwined family. Its proof in
`KPComplexSimpleJacquetFunctionalEquation`, by continuation along a line of parameters, needs three
facts about principal series of `GL_r(ℂ)`, proved here:

1. through every vector `h₀` of the principal series at a parameter `u₀` there is an explicit flat
   family, and along a complex line `u₀ + z c` with real direction `c` it depends on `z` through an
   exponential `exp(z β)`;
2. all members of a flat family are `U(r)`-finite as soon as one of them is;
3. the intertwining integral of a simple reflection `τ = (i j)`, `j = i + 1`, maps a `U(r)`-finite
   vector of the principal series of `(k, s)` with `Re(sᵢ - sⱼ) > 0` to a `U(r)`-finite vector of
   the principal series of `(k ∘ τ, s ∘ τ)`.

The construction in 1 is the standard one: a flat section is determined by its restriction to the
maximal compact subgroup `U(r)`, so it is the product of one member with a spherical function.

## Spherical powers

* `sphPow w` is the function `diag(a) u κ ↦ ∏ₗ (|aₗ|²)^{wₗ}` on `GL_r(ℂ)` (`a` diagonal, `u` upper
  unipotent, `κ ∈ U(r)`), defined as the extension
  `ComplexPrincipalSeriesExtension.extension w (fun _ => 1)` of the constant function `1` on `U(r)`.
* `sphPow_iwasawa`, `sphPow_mul_left`: its value on an Iwasawa decomposition, and its left
  covariance `sphPow w (diag(a) u g) = (∏ₗ (|aₗ|²)^{wₗ}) · sphPow w g`.
* `contMDiff_sphPow`: it is smooth. `sphPow_unitary`, `sphPow_mul_unitary`: it equals `1` on `U(r)`
  and is right `U(r)`-invariant. `sphPow_add`, `sphPow_zero`, `sphPow_ne_zero`: it is
  multiplicative in `w`, equals `1` at `w = 0`, and never vanishes.
* `logSph c x = log |sphPow c x|` for a real exponent vector `c`; `sphPow_line`:
  `sphPow (z c) x = exp(z · logSph c x)` for every `z ∈ ℂ`. `contDiff_logSph_comp`: `logSph c ∘ T`
  is smooth for every smooth map `T : ℂ → GL_r(ℂ)`.

## The flat family through a vector

* `lineFamily h₀ u₀ u = h₀ · sphPow (u - u₀)`.
* `lineFamily_mem`: if `h₀` is in the principal series of `kpComplexCharacterFamily k u₀`, then
  `lineFamily h₀ u₀ u` is in the principal series of `kpComplexCharacterFamily k u` for every `u`
  (the character identity is `principalSeriesCharacter_mul_prod`).
* `isKPComplexFlatFamily_lineFamily`: `lineFamily h₀ u₀` is a flat family in the sense of
  `IsKPComplexFlatFamily k`: its restriction to `U(r)` is `h₀` for every `u` (`lineFamily_unitary`).
  `lineFamily_self`: its member at `u₀` is `h₀`.
* `lineFamily_line`: `lineFamily h₀ u₀ (u₀ + z c) x = h₀ x · exp(z · logSph c x)` for a real
  direction `c`.
* `eq_lineFamily`: every flat family `F` satisfies `F s = lineFamily (F s₀) s₀ s`, because two
  vectors of the same principal series that agree on `U(r)` are equal
  (`ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary`).
* `mem_kFinite`: if `F s₀` is `U(r)`-finite, so is every `F s`. The right `U(r)`-translates of
  `F s = F s₀ · sphPow (s - s₀)` are the right translates of `F s₀` multiplied by the right
  `U(r)`-invariant function `sphPow (s - s₀)`, so their span is the image of a finite-dimensional
  space under a linear map.

## The intertwined vector

* `ofFn_eq_take_append`, `ofFn_comp_swap`: the list of the entries of `E` and of `E ∘ τ` cut at the
  positions `i`, `i + 1`.
* `intertwiningIntegral_swap_apply`: for `τ = (i j)` the intertwining integral of
  `kpComplexIntertwiningIntegral` is `(I_τ f)(g) = 2 ∫ f(chart v · g) dv` with Lebesgue measure on
  `ℂ`, where `chart v = s(1 + v E_ij)` (`ComplexSwapJacquet.chart`). The factor `2` is the density of
  the standard measure of `ℂ` with respect to Lebesgue measure.
* `intertwiningIntegral_mem`: the statement 3 above. The characters of the parameter `(k, s)` form a
  list `pre ++ [χᵢ, χⱼ] ++ post`, and those of `(k ∘ τ, s ∘ τ)` the list `pre ++ [χⱼ, χᵢ] ++ post`.
  The Library's strict swap intertwiner (`ComplexSwapJacquet.exists_strictSwapIntertwining_apply`)
  maps `U(r)`-finite vectors of the first principal series to `U(r)`-finite vectors of the second,
  for `Re(sᵢ - sⱼ) > 0`; it is given by `∫ f(chart v · g) dv`, so `I_τ f` is twice its value.
  The two descriptions of the
  `U(r)`-finite vectors are matched by `kFiniteFunctions_kpComplexCharacterFamily` of
  `KPComplexJacquetOpenCellBridge`.
