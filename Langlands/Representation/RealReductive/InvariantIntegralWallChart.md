# The walls of the ρ-cover in an exponential chart

Module `Langlands.Representation.RealReductive.InvariantIntegralWallChart`.

Let `R` have connected real points, `𝔥` a θ-stable Cartan subalgebra, `P` a positive system,
`H̃ = R.rhoCover 𝔥 P` the ρ-cover, `V = 𝔥 ∩ ⁰𝔤` and `x₀ ∈ H̃`. In the exponential chart
`Y ↦ x₀ · exp~ Y` the root characters become exponentials of linear forms, so near `x₀` the
walls `{ξ_β = 1}` are pieces of hyperplanes of `V`. The module proves the local form of the
smooth extension of a function over the walls of the noncompact imaginary roots (the
analytic step of Wallach 1988, 7.4.10, and Bouaziz 1994, 3.3.1): a function smooth off these
walls, with bounded derivatives, whose derivatives have no jumps across the walls, extends
smoothly over a small ball of the chart (`contDiffOn_extendFrom_chart`).

## The chart

- `rootCLM β`: the root `β` restricted to `V`, as a continuous linear map `V → ℂ`.
- `chartRoot x₀ β Y = ξ_β(x₀) e^{β(Y)}`, the character of `β` in the chart
  (`cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot`); `chartRoot_zero`, `chartRoot_add`,
  `continuous_chartRoot`.
- `chartRegular x₀ p`: the open set (`isOpen_chartRegular`) of `Y` with `chartRoot x₀ β Y ≠ 1`
  for every `β ∈ P` with `p β`; monotone in `p` (`chartRegular_mono`). With `p` the noncompact
  imaginary roots, the imaginary roots, or all roots, it is the chart of `H̃_{In-reg}`, of `H̃''`
  or of the regular set `H̃'` (`mul_rhoCoverExp_mem_iff`).
- `exists_ball_chartRoot x₀` (**the small ball**): there is `ρ > 0` such that on `ball 0 ρ`
  every `β ∈ P` has `|β(Y)| < 2π`, and `chartRoot x₀ β Y ≠ 1` whenever
  `chartRoot x₀ β 0 ≠ 1`.
- `chartRoot_eq_one_iff`: on the small ball, `chartRoot x₀ β Y = 1` if and only if
  `ξ_β(x₀) = 1` and `β(Y) = 0` (by `eq_zero_of_exp_eq_one_of_norm_lt`: `e^z = 1` and
  `|z| < 2π` give `z = 0`).
- `rootPartCLM β`: the real part of `β` on `V` if it is nonzero, otherwise the imaginary part;
  it is nonzero for a root (`rootPartCLM_ne_zero`, since a root does not vanish on `V`), and
  `β(Y) ≠ 0` when it is nonzero at `Y` (`apply_ne_zero_of_rootPartCLM_ne_zero`).
- `subset_closure_chartRegular`: in an open subset of the small ball the points off all walls
  are dense (`Langlands.Analysis.subset_closure_forall_ne_zero` with the forms `rootPartCLM β`).

## The walls of the noncompact imaginary roots

- `rootComponentCLM β b`: the real (`b = true`) or imaginary (`b = false`) part of `β` on `V`.
- `exists_independent_rootComponent` (**codimension two**): for an imaginary root `α` and a root
  `β ≠ ±α`, the imaginary part of `α` and the real or the imaginary part of `β` are linearly
  independent on `V`. This is the non-proportionality `eq_or_eq_neg_of_forall_im_eq_zero`.
- `chartSemiregular x₀ ρ`: the points of `ball 0 ρ` on the wall of exactly one noncompact
  imaginary root `α ∈ P` and on no wall of another root of `P`.
- `subset_closure_genericSegments_chart`: in the small ball, pairs of points of
  `chartRegular x₀ (noncompact imaginary)` joined by a segment meeting the walls only at
  finitely many semiregular points are dense in `ball 0 ρ × ball 0 ρ`. This is
  `Langlands.Analysis.subset_closure_genericSegments_of_hyperplanes`, with the hyperplanes
  `Im α = 0` of the noncompact imaginary roots with `ξ_α(x₀) = 1`, and the codimension-two
  subspaces given by `exists_independent_rootComponent` for pairs of distinct walls.

## Smooth extension in the chart

Let `E`, `F` be functions on `H̃` with `E` ρ-cover smooth on `H̃_{In-reg}` and `E = F` on the
regular set, and, for every word `u`, a bound `K` with `‖∂(u) E‖ ≤ K` on `H̃''`.

- `contDiffOn_chart`: `Y ↦ E (x₀ · exp~ Y)` is `C^∞` on the chart of `H̃_{In-reg}`
  (`contDiffAt_mul_rhoCoverExp`).
- `norm_iteratedFDeriv_chart_le`: the iterated derivatives of the chart function are bounded on
  the part of the small ball off the noncompact imaginary walls. On the chart of `H̃''` they are
  the derivatives `∂(u) E` along words of basis vectors
  (`rhoCoverIteratedDerivative_mul_rhoCoverExp`, `Langlands.Analysis.lineDerivWord_ofFn`), so
  `Langlands.Analysis.norm_le_of_forall_basis_le` bounds them; the bound extends by continuity,
  since the points off all walls are dense.
- `exists_tendsto_iteratedFDeriv_chart`: assume that for every noncompact imaginary root
  `α ∈ P` there is `T ∈ V` with `Im α(T) = 1` such that at every `x ∈ H̃` with `ξ_α(x) = 1` and
  `ξ_β(x) ≠ 1` for the roots `β ∈ P`, `β ≠ ±α`, any one-sided limits at `0` of
  `t ↦ ∂(u) F (x · exp~ (t T))` agree. Then at every semiregular point of the chart, every
  iterated derivative of the chart function has a limit from off the noncompact imaginary
  walls. Near such a point only the wall `Im α = 0` remains, and
  `Langlands.Analysis.exists_tendsto_of_sides` applies with the bound of the next derivative;
  the one-sided limits of the `k`-th derivative along `T` agree because, evaluated at each tuple
  of vectors, they are one-sided limits of derivatives `∂(u) F` along the curve, which agree by
  hypothesis.
- `contDiffOn_extendFrom_chart`: under the same hypotheses, the extension by limits from the
  chart of `H̃_{In-reg}` of `Y ↦ E (x₀ · exp~ Y)` is `C^∞` on the small ball: the Euclidean
  theorem `Langlands.Analysis.contDiffOn_extendFrom_of_genericSegments` applies with the three
  previous items and the density of generic segments.
