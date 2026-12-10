# Polynomial coordinates on the standard charts of `ℙⁿ_Y`

Let `Y` be an affine scheme of finite type over `ℂ`, `π : ℙⁿ_Y ⟶ Y` the projection, and
`b₁, …, b_M` generators of the `ℂ`-algebra `Γ(Y, 𝒪_Y)`. On the standard chart `D₊(X i)` of
`ℙⁿ_Y` the functions `b_k ∘ π` together with the ratios `X l / X i`, `l ≠ i`, are coordinates in
the sense of the module `ComplexAffineOpenNormalForm`: at the complex points of the chart, every
regular function on the chart is a polynomial in them (hypothesis `hpoly` there), and each of
them is regular on the chart (hypothesis `hcoord`). Replacing one ratio while keeping the point of
`Y` and the other ratios is a substitution of the kind used in `ComplexAffineOpenCircleIntegral`.

This is the familiar fact `D₊(X i) ≅ 𝔸ⁿ_Y`, `Γ(D₊(X i)) = Γ(Y)[X l / X i]`, read on complex
points. The declarations live in `Langlands.Cohomology.ArtinComparison.TwistFrames`, and use the
chart points `chartPoint`, `fibrePoint` of the module `ProjectiveSpaceChartPoints` and the chart
maps `chartMap`, `chartEval` of `ProjectiveSpaceChartMaps`.

## Generators

- `exists_surjective_eval₂Hom_of_finiteType`: for a ring map `φ : R → A` of finite type, some
  tuple `b : Fin M → A` makes the evaluation `R[x₁, …, x_M] → A` extending `φ` and sending `x_k`
  to `b k` (`MvPolynomial.eval₂Hom φ b`) surjective.
- `exists_generators Y`: for `Y` affine and locally of finite type over `ℂ`, there are
  `b : Fin M → Γ(Y, ⊤)` with `MvPolynomial.eval₂Hom (constants Y) b` surjective.

## The affine chart

- `affineChartMap Y i : 𝔸(Fin n; Y) ⟶ ℙⁿ_Y` is the chart map whose homogeneous coordinates are
  the affine coordinates with `1` inserted at position `i`; `affineChartMap_preimage`: the
  preimage of `D₊(X i)` is everything.
- `affinePoint Y y z` is the complex point of `𝔸ⁿ_Y` over `y` with coordinates `z`;
  `affinePoint_comp_affineChartMap`: its image is `fibrePoint Y i y z`. `insertNth_comp` is the
  auxiliary identity `f ∘ insertNth i 1 z = insertNth i 1 (f ∘ z)` for `f 1 = 1`.
- `complexLocalValue_fibrePoint_eq`: the value of a regular function on the chart at
  `fibrePoint Y i y z` is the value of its pullback along `affineChartMap` at `affinePoint Y y z`.
- `exists_eq_eval₂Hom_coord`: for `Y` affine, every global function on `𝔸ⁿ_Y` is a polynomial in
  the coordinates with coefficients from `Γ(Y)`, by Mathlib's `AffineSpace.isoOfIsAffine`.
- `ratioSection Y i l` is the section `X l / X i` over `D₊(X i)`, and
  `complexLocalValue_ratioSection_fibrePoint`: its value at `fibrePoint Y i y z` is `z j` for
  `l = i.succAbove j`.

## Chart coordinates

- `chartCoords Y b i x : Fin M ⊕ Fin n → ℂ` lists the values `b_k (π x)` and the ratios
  `(X (i.succAbove j) / X i)(x)` (values of sections over the chart, so `0` by the convention of
  `complexLocalValue` when `x` is outside the chart).
- `chartCoords_fibrePoint`: at `fibrePoint Y i y z` these are `b_k(y)` and `z`.
- `eq_fibrePoint_chartCoords`: every complex point `x` of the chart is the fibre point over `π x`
  with the ratios of `x` as affine coordinates.
- `chartCoords_poly` (`hpoly` for the chart): if the `b_k` generate `Γ(Y)`, every regular
  function `g` on `D₊(X i)` is, at the complex points of the chart, `P (chartCoords Y b i x)` for
  a polynomial `P` over `ℂ`. Proof: pull `g` back along `affineChartMap` and write it as a
  polynomial `p` over `Γ(Y)` in the affine coordinates (`exists_eq_eval₂Hom_coord`). The map
  `ℂ[b, z] → Γ(Y)[z]` sending the variables `b_k` to the constants `b_k` and `z_j` to `z_j` is
  surjective since the `b_k` generate `Γ(Y)`, so `p` has a preimage `P`. Evaluating at the
  affine point over `π x` with the ratios of `x` (`eq_fibrePoint_chartCoords`,
  `complexLocalValue_fibrePoint_eq`) gives the claim.
- `chartCoords_regular` (`hcoord` for the chart): at the complex points of the chart, each chart
  coordinate is the value of a regular function on the chart (`b_k` pulled back along `π`, or a ratio section).

## Substitution of one ratio

- `chartSubst Y b i j x ζ` is the fibre point over `π x` whose affine coordinates are the ratio
  entries of `chartCoords Y b i x` with the `j`-th replaced by `ζ` (for `x` in the chart these are
  the ratios of `x`; outside it the ratio values are `0` by the convention of
  `complexLocalValue`); `chartSubst_mem`: it lies in the chart, and `chartCoords_chartSubst`:
  its chart coordinates are `update (chartCoords Y b i x) (inr j) ζ`, for every `x`.
