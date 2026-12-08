# The Jacquet integral of `GL_r(ℂ)` in stages through a simple reflection

Module `Langlands.Covering.KazhdanPatterson.KPComplexSimpleStages`, namespace
`Langlands.KazhdanPatterson.SimpleStages`.

Let `w₀` be the long element of `S_r` (`Fin.revPerm`) and `τ = (i j)` a simple reflection,
`j = i + 1`. Since `w₀ = w₁ τ` with `w₁ = w₀ τ` and `ℓ(w₀) = ℓ(w₁) + 1`, the unipotent group
`N = U ∩ w₀ U⁻ w₀⁻¹` over which the Jacquet integral of Kazhdan–Patterson (*Metaplectic forms*,
§I.6) is taken factors as `N = (w₁ N_τ w₁⁻¹) · N_{w₁}`, where `N_τ = {1 + y E_ij}` is the root
group of `τ`. This module writes the Jacquet integral

`J f = ∫_N ē(n) f(w₀⁻¹ n) dn`

of the statement module `KPComplexJacquetFunctionalEquationStatement` as an iterated integral:
an outer integral over the coordinates `X` of `N_{w₁}` and an inner one-variable integral over
the root coordinate `y` of `τ`. The factorization and the iterated integral are computations of
this module. The module `KPComplexSimpleContinuation` continues the inner integral across the wall
`Re(tᵢ - tⱼ) = 0`. The module `KPComplexSimpleJacquetFunctionalEquation` uses that continuation to
prove the functional equation of Kazhdan–Patterson, Theorem I.6.6, for the simple reflection `τ`.

## Conventions

The measure on each coordinate is `complexStandardMeasure.measure`, which is twice Lebesgue
measure (`complexStandardMeasure_measure`), and `kpComplexCoordinateMeasure` is its product over
the inversion roots. The character `e(z) = complexStandardCharacter z = exp(4πi Re z)` has
conjugate `traceChar (-z)` (`conj_complexStandardCharacter`). The element
`chart i j hj y = s · (1 + y E_ij)` (Library `ComplexSwapJacquet.chart`, `s` the matrix of the
transposition) equals `τ⁻¹ n_τ(y)` for the permutation matrix of `τ` and the coordinate
`n_τ(y) = 1 + y E_ij` of `N_τ` (`permutation_swap_inv_mul`).

## The factorization `w₀ = w₁ τ`

* `cofactor i j = Fin.revPerm * Equiv.swap i j` is `w₁`, and `cofactor_mul_swap` gives
  `w₁ τ = w₀`.
* `inversionCount_cofactor`: `w₁` has exactly one inversion fewer than `w₀`; `cofactor_apply_i`,
  `cofactor_apply_j`, `cofactor_apply_j_eq` compute `w₁ i` and `w₁ j`.
* `isInversionRoot_cofactor_mul_swap_iff`, `isInversionRoot_swap_iff`: the inversion roots of
  `w₁ τ` and of `τ`; `root hj` is the single root `(i, j)` of `τ` (`eq_root`, `rootUnique`).
* `inversionCoordinates_swap_symm_val`: the element of `N_τ` with coordinate `y` is the
  transvection `1 + y E_ij`.

## The stage coordinates

* `stageMap hj (y, X)` is the coordinate vector, in the coordinates of `N` for `w₀ = w₁ τ`, of
  the product `w₁ n_τ(y) w₁⁻¹ · n_{w₁}(X)`, formed with the Library's `inversionProduct`.
* `measurePreserving_stageMap`: `stageMap` carries the product measure on `ℂ × ℂ^{N_{w₁}}` to
  the coordinate measure of `N`. This rests on the Library theorem
  `inversionProduct_measurePreserving`.
* `stageMap_symm_val` writes the group element of `stageMap hj (y, X)` as this product.

## The integrand

* `stageIntegrand w f x = conj (e(∑ superdiagonal coordinates of x)) · f(w⁻¹ n(x))`, the
  integrand of the Jacquet integral of `w` in the coordinates of `U ∩ w U⁻ w⁻¹`; for `w = w₀` it
  is the integrand `kpComplexCoordinateJacquetIntegrand` of the statement module
  (`stageIntegrand_revPerm`, by definition).
* `superdiagonal m = ∑ₐ m_{a,a+1}`. `sum_coordinates_eq_superdiagonal` identifies the sum of the
  superdiagonal coordinates with the superdiagonal sum of the matrix `n(x)`;
  `superdiagonal_add`, `superdiagonal_single_mul`, `superdiagonal_transvection_mul` compute it
  for products with a root element of a simple root.
* `permutation_conj_transvection`: conjugating a transvection `1 + y E_ab` by the permutation
  matrix of `w` gives `1 + y E_{w a, w b}`. `inversionCoordinates_symm_diag`: the diagonal
  entries of `n(x)` are `1`.
* `stageIntegrand_stageMap` (the key identity): at the stage coordinates,

  `stageIntegrand w₀ f (stageMap (y, X)) = traceChar(-y) · stageIntegrand w₁ (g ↦ f(chart y · g)) X`.

  Indeed `w₀⁻¹ · w₁ n_τ(y) w₁⁻¹ · n_{w₁}(X) = (τ⁻¹ n_τ(y)) · w₁⁻¹ n_{w₁}(X)`, and the
  superdiagonal sum of `w₁ n_τ(y) w₁⁻¹ · n_{w₁}(X)` is `y` plus that of `n_{w₁}(X)`, because
  `w₁` maps the simple root `(i, j)` to the simple root `(w₁ i, w₁ j)`.
* `stageIntegrand_eq`, `norm_stageIntegrand`, `continuous_stageIntegrand`,
  `continuous_traceChar`: the integrand written with `traceChar`, its norm `|f(w⁻¹ n(x))|`, and
  its continuity for continuous `f`.

## The Jacquet integral in stages

* `integral_stage`, `kpComplexCoordinateJacquetIntegral_eq_stages`: for continuous `f` whose
  Jacquet integrand is integrable,

  `J f = ∫_X stageIntegrand w₁ (g ↦ ∫_y traceChar(-y) f(chart y · g) dy) X dX`.

  The proof transports the integral along `stageMap` (`measurePreserving_stageMap`), rewrites
  the integrand by `stageIntegrand_stageMap`, and applies Fubini's theorem; the inner integral
  is pulled inside `stageIntegrand w₁` because the outer character factor does not depend on `y`.
* `lintegral_stage`, `lintegral_kpComplexCoordinateJacquetIntegrand_eq_stages`: for continuous
  `f`, the `L¹` norm of the Jacquet integrand is

  `∫⁻_X ∫⁻_y |f(chart y · w₁⁻¹ n_{w₁}(X))| dy dX`

  (Tonelli's theorem, no integrability hypothesis). This reduces the integrability of the
  Jacquet integrand to estimates of one-variable integrals along the root of `τ`.
