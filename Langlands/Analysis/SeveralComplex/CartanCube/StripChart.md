# Strip coordinates on `ℂ^κ × Δ` and their exhaustion by cubes

Module `Langlands.Analysis.SeveralComplex.CartanCube.StripChart`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The product `ℂ^κ × Δ` of complex affine space with an open polydisc `Δ ⊆ ℂ^ι` is biholomorphic
to `ℂ^κ × strip^ι`, `strip = {|im z| < π/2}`. For finite `κ` and finite `ι` (either may be
empty) the strip product has an explicit exhaustion by closed cubes, each inside the interior of
the next. (When `ι` is empty, `polySet` and `stripSet` are both the whole space and the expanding
closed boxes in the `κ` coordinates exhaust it directly; the strip coordinates make one uniform
construction for all finite `ι`. Finiteness of `κ` is needed: for `κ = ℕ` and empty `ι`, the
point with `k`-th coordinate `k` lies in no box.) This module constructs the biholomorphism and
the exhaustion, and the precomposition of holomorphic charts with biholomorphisms.

## Results

- `HolChart.precomp c Y' V hV g h …`: for a holomorphic chart `c : HolChart P σ`, open sets `Y'`
  and `V ≤ c.Y`, and maps `g`, `h` of `σ → ℂ` with `g` mapping `Y'` into `V`, `h` mapping `V`
  into `Y'`, mutually inverse there, `g` analytic at the points of `Y'` and `h` analytic at the
  points of `V`, the chart with domain `Y'` (`precomp_Y`), range `c.Φ V` (`precomp_range`),
  `toFun = c.toFun ∘ g` and `invFun = h ∘ c.invFun`.
- `HolChart.Φ_Y : c.Φ c.Y = c.range`.
- `thHalf z = (exp z - 1)/(exp z + 1)` (that is, `tanh (z/2)`) and
  `thHalfInv u = log ((1 + u)/(1 - u))`: for `|im z| < π/2`, `‖thHalf z‖ < 1`
  (`norm_thHalf_lt_one`) and `thHalfInv (thHalf z) = z`; for `‖u‖ < 1`,
  `|im (thHalfInv u)| < π/2` (`abs_im_thHalfInv_lt`) and `thHalf (thHalfInv u) = u`; both are
  analytic there (`analyticAt_thHalf`, `analyticAt_thHalfInv`).
- `stripSet : Opens (κ ⊕ ι → ℂ)`, the points with `|im ξ (inr j)| < π/2` for all `j`
  (`mem_stripSet`), and `polySet c₀ r`, the points with `‖x (inr j) - c₀ j‖ < r` for all `j`
  (`mem_polySet`).
- `stripMap c₀ r` (identity on the `κ` coordinates, `ξ_j ↦ c₀ j + r · thHalf ξ_j` on the `ι`
  coordinates) and `stripInv c₀ r` (`x_j ↦ thHalfInv ((x_j - c₀ j)/r)`): for `r > 0` they map
  `stripSet` and `polySet c₀ r` into each other (`mapsTo_stripMap`, `mapsTo_stripInv`), are
  mutually inverse there (`stripMap_stripInv`, `stripInv_stripMap`), and are analytic there
  (`analyticAt_stripMap`, `analyticAt_stripInv`).
- `stripCube m : Cube (κ ⊕ ι)`: the cube with `|re|, |im| ≤ m + 1` in the `κ` coordinates and
  `|re| ≤ m + 1`, `|im| ≤ (π/2)(1 - 1/(m + 1))` in the `ι` coordinates (`stripBound`,
  `stripHeight`, `mem_stripCube`). It lies in the interior of `stripCube (m + 1)`
  (`stripCube_subset_interior`) and in `stripSet` (`stripCube_subset_stripSet`), and every point
  of `stripSet` lies in some `stripCube m` (`exists_mem_stripCube`).

## Proofs

`HolChart.precomp` checks the chart axioms by composing with the axioms of `c`; holomorphy is
transferred with `AnalyticAt.comp`. For the one-variable maps: `|im z| < π/2` gives
`re (exp z) > 0`, so `exp z + 1 ≠ 0` and `‖exp z - 1‖ < ‖exp z + 1‖`; for `‖u‖ < 1`,
`(1 + u)/(1 - u)` has positive real part, so the principal logarithm is analytic there with
imaginary part in `(-π/2, π/2)`. The two maps are inverse: `thHalf (thHalfInv u) = u` by
`Complex.exp_log`, and `(1 + thHalf z)/(1 - thHalf z) = exp z` gives `thHalfInv (thHalf z) = z`
by `Complex.log_exp`. `stripHeight m` increases to `π/2`, which gives the interior inclusion (the cube
`stripCube m` lies in the open box with the bounds of `stripCube (m + 1)`) and the exhaustion
(a point with `|im ξ_j| < π/2` satisfies `|im ξ_j| ≤ stripHeight m` for large `m`, and its real
parts and `κ` coordinates are bounded by `m + 1` for large `m`).
