# Closed sets finite over affine space with analytic étale part are Zariski closed

This module gives a criterion for a closed subset of `ℂ^ι` to be the common zero set of
the polynomials vanishing on it. The criterion is phrased in terms of a polynomial
projection to `ℂ^κ` with monic equations for the coordinates. It isolates the analytic
part of a proof of Chow-type algebraicity results (Serre, *Géométrie algébrique et
géométrie analytique*, 1956, §19, Proposition 14) that avoids Chow's lemma. The data
come from a Noether normalization: compare
`Langlands.CommutativeAlgebra.exists_noetherNormalization_separable`.

## Definitions

- `polyMap P : (ι → ℂ) → κ → ℂ` is the polynomial map with components `P k`.
- `FiniteProjectionData ι κ` packages a closed set `Y ⊆ ℂ^ι` together with
  polynomials `P : κ → MvPolynomial ι ℂ`, monic polynomials `μ j` in one variable with
  coefficients in `MvPolynomial κ ℂ`, and a nonzero `δ ∈ MvPolynomial κ ℂ`. Write
  `π = polyMap P`. The fields require that every `y ∈ Y` and every coordinate `j`
  satisfy `μ j (π y) (y j) = 0`, and that for `δ(c) ≠ 0` every root of `μ j (c)` is
  simple. In the application `Y` is the image of an analytic set in affine coordinates,
  `π` a Noether normalization, `μ j` the minimal polynomial of the `j`-th coordinate and
  `δ` a common denominator of the Bezout identities between `μ j` and its derivative.
- For `D : FiniteProjectionData ι κ`: `D.fiber c` is the set of points of `Y` over `c`,
  `D.degreeBound = ∏ j, natDegree (μ j)`, `D.coordBound c` is a coordinate bound
  coming from the monic equations, and `D.charPoly Λ c = ∏_{y ∈ fiber c} (X - Λ(y))`
  for a linear form `Λ(y) = ∑ j, Λ j * y j`.

## Results about the data

- Each fibre lies in the product of the root sets of the `μ j (c)`. Hence it is finite
  with at most `degreeBound` points (`fiber_finite`, `card_fiber_le`).
- Every `y ∈ Y` satisfies `‖y‖ ≤ coordBound (π y)`. This uses the Cauchy bound on roots
  of monic polynomials (`Langlands.AlgebraicGeometry.PointTopology.norm_root_le_one_add_sum`).
  Consequently `Y ∩ π⁻¹(K)` is compact for every compact `K` (`isCompact_preimage`).
- `exists_sheet`: at a point `y ∈ Y` with `δ(π y) ≠ 0`, the simple-root implicit
  function theorem (`exists_analyticAt_eq_of_eval_eq_zero`) applied to each coordinate
  gives an analytic `Φ` with `Φ(π y) = y` and `y' = Φ(π y')` for all `y' ∈ Y` near `y`.
- `exists_sheets`: if moreover `π` is locally open on `Y` at every point of the fibre
  over `c`, then for `c'` near `c` the fibre over `c'` is the injective image of the
  fibre over `c` under the sheets `y ↦ Φ_y(c')`. The proof separates the finitely many
  sheets by a radius and uses compactness of `Y ∩ π⁻¹(closedBall c 1)` to keep the
  fibres near `c` inside the sheet neighbourhoods.
- `analyticAt_coeff_charPoly`: under the same hypotheses, the coefficients of
  `charPoly Λ` are analytic at `c`. They are symmetric functions of the analytic sheet
  values (`analyticAt_coeff_prod_X_sub_C`).
- `exists_norm_coeff_charPoly_le`: the coefficients of `charPoly Λ` grow at most
  polynomially in `c`. This follows from `norm_coeff_prod_X_sub_C_le`, the coordinate
  bound and the bound on the number of points of a fibre.
- `exists_mem_of_eq_zero`: suppose a continuous function `q` agrees off `δ = 0` with
  `c' ↦ charPoly Λ c' (w)`, and `q(c) = 0`. Then some `y ∈ Y` over `c` has `Λ(y) = w`.
  Otherwise `(π, Λ)` maps the compact set `Y ∩ π⁻¹(closedBall c 1)` to a closed set
  missing `(c, w)`. Then at points `c'` near `c` off `δ = 0` (they are dense,
  `dense_setOf_eval_ne_zero`) each factor of `charPoly Λ c' (w)` has norm at least some
  `η ∈ (0, 1]`, so `|q(c')| ≥ η^{degreeBound}`. This contradicts `q(c) = 0`.
- `image_mem_nhds_of_param`: let `y ∈ Y` with `δ(π y) ≠ 0`. Suppose `Y` contains, near
  `y`, the image of an analytic map `u : ℂ^n → ℂ^ι` through `y` with injective
  differential, and `card κ ≤ n`. Then `π` maps every neighbourhood of `y` in `Y` onto
  a neighbourhood of `π y`. Near `y` the map `u` factors through the sheet as
  `Φ ∘ π ∘ u`, so `π ∘ u` has injective differential. By the dimension count it is
  invertible, and the inverse function theorem
  (`HasStrictFDerivAt.map_nhds_eq_of_equiv`) applies.

## Main theorem

`FiniteProjectionData.mem_of_forall_eval_eq_zero`: let `D` be finite projection data
with `card κ ≤ n`. Suppose:

- every point of `Y` is a limit of points `y' ∈ Y` with `δ(π y') ≠ 0`;
- at every such point `y'` the set `Y` contains, near `y'`, the image of an analytic
  map from `ℂ^n` through `y'` with injective differential.

Then every `ζ ∈ ℂ^ι` at which all polynomials vanishing on `Y` vanish lies in `Y`.

Proof. Let `c = π ζ` and choose a linear form `Λ` separating `ζ` from the other points of
the finite fibre over `c` (`exists_linear_separating`). By the local openness result and
`analyticAt_coeff_charPoly`, each coefficient of `charPoly Λ` is analytic off `δ = 0`.
It also grows polynomially. By `exists_mvPolynomial_eq_of_analyticAt_of_growth` it
agrees off `δ = 0` with a polynomial `Q k`. The polynomial
`F(y) = ∑_{k ≤ degreeBound} (Q k)(π y) · Λ(y)^k` vanishes on `Y`. Indeed at points of
`Y` off `δ = 0` it is `charPoly Λ (π y)` evaluated at the root `Λ(y)`, and those points
are dense in `Y`. Hence `F(ζ) = 0`. By `exists_mem_of_eq_zero` there is `y ∈ Y` over `c`
with `Λ(y) = Λ(ζ)`. If `ζ` were not in `Y`, then `y ≠ ζ`, and `Λ(y) = Λ(ζ)` would
contradict the choice of `Λ`. Hence `ζ ∈ Y`.
