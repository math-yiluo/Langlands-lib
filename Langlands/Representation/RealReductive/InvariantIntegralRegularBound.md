# Weighted bounds on `H̃''` from the regular points

Module `Langlands.Representation.RealReductive.InvariantIntegralRegularBound`.

## Main result

`RealReductiveGroup.weightedNorm_le_of_regular`: let `R` have connected real points, `𝔥` a
θ-stable Cartan subalgebra and `P` a positive system. Let `E` be a function on the ρ-cover that
is smooth (`IsRhoCoverSmoothOn`) on the set `H̃''` of points where no imaginary root character
is `1` (`rhoCoverImaginaryRegularSet`). Fix a word `u` in `𝔥 ∩ ⁰𝔤` and reals `r`, `K`. If

`(1 + σ(h))^r ‖∂(u) E(y)‖ ≤ K`

at every regular point `y = (h, z)` (`rhoCoverRegularSet`; `σ` is `cartanLength`, `∂(u)` is
`rhoCoverIteratedDerivative`), then the same bound holds at every point of `H̃''`.

This is how the Schwartz bounds of clause (a) of `InvariantIntegralRegularityStatement`
(Wallach 1988, 7.4.10, printed pp. 249–250) pass from the regular set to `H̃''`.

## Proof

Fix `x ∈ H̃''` and work in the exponential chart `Y ↦ x · exp~ Y`. Take a ball `B` about `0`
on which the chart meets no further root walls (`exists_ball_chartRoot`) and let `Ω` be the
intersection of `B` with the open set where no imaginary root character is `1`
(`chartRegular`); `0 ∈ Ω` because `x ∈ H̃''`. On `Ω` the function `Y ↦ E(x · exp~ Y)` is smooth
(`contDiffAt_mul_rhoCoverExp`), and `∂(u) E(x · exp~ Y)` is its `|u|`-th derivative at `Y`
evaluated on the letters of `u` (`rhoCoverIteratedDerivative_mul_rhoCoverExp`,
`lineDerivWord_ofFn`). Hence the weighted quantity
`Y ↦ (1 + σ(x · exp~ Y))^r ‖∂(u) E(x · exp~ Y)‖` is continuous at `0`: `σ` is continuous
(`continuous_cartanLength_of_traceForm`) and so is the iterated derivative on `Ω`.

The regular points of the chart are dense near `0` (`subset_closure_chartRegular`), and at
them the quantity is at most `K` by hypothesis. A function continuous at a point of the
closure of a set on which it is at most `K` is at most `K` there
(`Langlands.Analysis.le_of_mem_closure_of_forall_le`), which gives the bound at `Y = 0`, that is
at `x`.
