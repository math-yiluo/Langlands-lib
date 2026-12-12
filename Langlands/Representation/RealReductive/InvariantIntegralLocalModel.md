# Smooth extension of a function on the ρ-cover from local models

Module `Langlands.Representation.RealReductive.InvariantIntegralLocalModel`.

Throughout, `R` has connected real points, `𝔥` is a θ-stable Cartan subalgebra and `P` a
positive system; `x · exp~ Y` is the exponential chart of the ρ-cover `H̃` at `x`
(`rhoCoverExp`), and `chartRegular x S` is the open set of `Y` at which no root character in
`S` is `1` at `x · exp~ Y`.

## Definitions

- `RealReductiveGroup.regularExtension F x`: the limit at `0` of `Y ↦ F(x · exp~ Y)` taken from
  the regular points of the chart (`extendFrom` on `chartRegular x (fun _ => True)`).

## Main results

- `RealReductiveGroup.regularExtension_of_localModel`: let `U` be a set of points of `H̃`
  containing the regular set `H̃'`. Suppose that at every `x₀ ∈ U` there are an open
  neighbourhood `Ω` of `0` and a function `g` smooth on `Ω` with `F(x₀ · exp~ Y) = g(Y)` at the
  `Y ∈ Ω` for which `x₀ · exp~ Y` is regular. Then `regularExtension F` is smooth on `U`
  (`IsRhoCoverSmoothOn`) and agrees with `F` on `H̃'`.
- `RealReductiveGroup.contDiffAt_mul_rhoCoverExp_prod`: for a family `E y a` with a parameter
  `a` in a normed space `V`, if `(Y, a) ↦ E(y · exp~ Y, a)` is smooth at `(0, a₀)` for every `y`
  in a set `U` and every `a₀`, then `(Y, a) ↦ E(x · exp~ Y, a)` is smooth at `(Y₀, a₀)` whenever
  `x · exp~ Y₀ ∈ U`.

These are used to build the smooth extensions of the invariant integral in clauses (a) and (c)
of `InvariantIntegralRegularityStatement` (Wallach 1988, 7.4.10, printed pp. 249–250).

## Auxiliary results

- `regularExtension_mul_rhoCoverExp`: `regularExtension F (x₀ · exp~ Y)` is the limit at `Y` of
  `Z ↦ F(x₀ · exp~ Z)` from `chartRegular x₀`, since `exp~` is additive
  (`mul_rhoCoverExp_add`, `chartRegular_mul_rhoCoverExp`, `extendFrom_comp_add`).
- `mul_rhoCoverExp_mem_regularSet_iff`: `x₀ · exp~ Y` is regular if and only if
  `Y ∈ chartRegular x₀ (fun _ => True)`.

## Proof

For `regularExtension_of_localModel`, shrink `Ω` at `x₀` to `Ω ∩ B`, with `B` a ball about `0`
on which the chart meets no further root walls (`exists_ball_chartRoot`). In `Ω ∩ B` the regular
points of the chart are dense (`subset_closure_chartRegular`), and `F(x₀ · exp~ ·)` agrees with
the continuous function `g` on them, so its limit from the regular points at every
`Y ∈ Ω ∩ B` is `g(Y)` (`extendFrom_eq`). Thus `regularExtension F (x₀ · exp~ Y) = g(Y)` near
`0`, which gives smoothness at `x₀` (`isRhoCoverSmoothOn_iff`); at a regular `x₀`, both
`regularExtension F x₀` and `F x₀` equal `g(0)`.

For `contDiffAt_mul_rhoCoverExp_prod`, `E(x · exp~ Y, a) = E((x · exp~ Y₀) · exp~ (Y − Y₀), a)`,
so the function is the smooth chart function at `x · exp~ Y₀ ∈ U` composed with the affine map
`(Y, a) ↦ (Y − Y₀, a)`.
