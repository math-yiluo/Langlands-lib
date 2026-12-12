# Smooth extension of the invariant integral over the noncompact imaginary walls

Module `Langlands.Representation.RealReductive.InvariantIntegralWallExtension`.

## Main result

`RealReductiveGroup.invariantIntegralExtension_of_regularity_of_jumpRelation`:

```
(hreg : InvariantIntegralRegularityStatement.{u, v})
(hjr : InvariantIntegralJumpRelationStatement.{u, v}) :
InvariantIntegralExtensionStatement.{u, v}
```

The smooth extension of Harish-Chandra's invariant integral `F_f` to the whole ρ-cover, when
the orbital integrals of `f` on the Cartan subgroups of larger split rank vanish
(`InvariantIntegralExtensionStatement`; Wallach 1988, 7.4.10; Bouaziz 1994, 3.3.1), follows
from the regularity theorem (`InvariantIntegralRegularityStatement`, Wallach 1988, 7.4.6,
7.4.8–7.4.10) and the jump relation across the walls of the noncompact imaginary roots
(`InvariantIntegralJumpRelationStatement`). The module proves this implication. It does not
prove the regularity theorem or the jump relation.

The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The extension over the walls

Let `R` have connected real points, `𝔥` a θ-stable Cartan subalgebra, `P` a positive system,
`H̃ = R.rhoCover 𝔥 P`, `exp~ = R.rhoCoverExp hR hh hP` and `V = 𝔥 ∩ ⁰𝔤`.

- `wallExtension hR hh hP E x`: the limit at `0` of `Y ↦ E (x · exp~ Y)` from the points of the
  chart off the walls of the noncompact imaginary roots (`extendFrom` of the chart function on
  `chartRegular x (noncompact imaginary)`, evaluated at `0`).
- `wallExtension_mul_rhoCoverExp`: in the chart at `x₀`, `wallExtension E (x₀ · exp~ Y)` is the
  extension by limits of `Z ↦ E (x₀ · exp~ Z)` at `Y`; this uses `extendFrom_comp_add`
  (extension by limits commutes with translations), `chartRoot_mul_rhoCoverExp` and
  `chartRegular_mul_rhoCoverExp` (the chart at `x₀ · exp~ Y` is the chart at `x₀` translated by
  `Y`).
- `wallExtension_mul_rhoCoverExp_of_mem`, `wallExtension_eq`: if `E` is ρ-cover smooth on
  `H̃_{In-reg}` (`rhoCoverNoncompactRegularSet`), the extension equals `E` there.
- `HasNoWallJumps F`: for every noncompact imaginary `α ∈ P` there is `T ∈ V` with
  `Im α(T) = 1` such that, at every `x` with `ξ_α(x) = 1` and `ξ_β(x) ≠ 1` for the roots
  `β ∈ P`, `β ≠ ±α`, any one-sided limits at `0` of `t ↦ ∂(u) F (x · exp~ (t T))` agree, for
  every word `u`.

Let now `E` be ρ-cover smooth on `H̃_{In-reg}`, `E = F` on the regular set, `‖∂(u) E‖`
bounded on `H̃''` (`rhoCoverImaginaryRegularSet`) for every word `u`, and `HasNoWallJumps F`.

- `contDiffOn_wallExtension_chart`: in the chart at any `x₀` the extension is `C^∞` on the small
  ball of `exists_ball_chartRoot` (`contDiffOn_extendFrom_chart`).
- `isRhoCoverSmoothOn_wallExtension`: the extension is ρ-cover smooth on all of `H̃`.
- `weightedNorm_wallExtension_le`: a bound `(1 + σ(h))^r ‖∂(u) E‖ ≤ K` on `H̃''`
  (`σ = R.cartanLength`) holds for the extension at every point of `H̃`. In the chart at `x`
  the left side is continuous in `Y`; at the points off all walls it is the bound for `E`, and
  these points are dense near `0` (`subset_closure_chartRegular`,
  `Langlands.Analysis.le_of_mem_closure_of_forall_le`).
- `hasCompactSupport_wallExtension`: if `F` has compact support, so has the extension: outside
  the support of `F` the extension vanishes at the points off all walls near `x`, hence at `x` by
  continuity.

## The invariant integral

- `exists_isCompatible_cartanSubgroup`: every Cartan subgroup carries a Haar measure, right
  invariant since the group is commutative, and a compatible measure on the quotient
  (`IsCompatible`).
- `schwartzDerivativeSeminorm_lt_top` in `RhoCoverOneSidedLimits` gives finite seminorms
  of a Schwartz function for all real weights (monotonicity in the weight, `HarishChandraSchwartz.nu_mono`).
- `hasNoWallJumps_invariantIntegral`: under the vanishing hypothesis of
  `InvariantIntegralExtensionStatement`, `HasNoWallJumps (R.invariantIntegral 𝔥 P ν f)`. The jump
  relation gives, for a noncompact imaginary `α ∈ P` and a point `x` on the wall of `α` only,
  the Cayley transform `𝔥'` of `𝔥` by `α`, of split rank one larger, and expresses the jump of
  `∂(u) F_f` at `x` along `T` as a multiple of a derivative of any smooth extension `E'` (on
  `H̃'_{In-reg}`) of the invariant integral `F_f^{H'}` of `𝔥'`. By the vanishing hypothesis
  `F_f^{H'}` is zero at the regular points of `H̃'` (regular points of the cover are regular,
  `isRegular_of_mem_rhoCoverRegularSet`), so `E' = 0` is admissible
  (`isRhoCoverSmoothOn_zero`, `rhoCoverDerivative_zero`) and the jump is zero.

## Proof of the main result

Given the data of `InvariantIntegralExtensionStatement`, the regularity theorem supplies a
function `E_c`, ρ-cover smooth on `H̃_{In-reg}` and equal to `F_f` on the regular set, with
finite weighted seminorms `sup_{H̃''} (1 + σ)^r ‖∂(u) E_c‖` bounded by finitely many Schwartz
seminorms of `f`, and compact support of `F_f` when `f` has compact support. The seminorm bounds
give the bounds on `H̃''` (with `r = 0` for the plain bounds), and
`hasNoWallJumps_invariantIntegral` the absence of jumps. The extension `wallExtension E_c` is
then the required function: smooth on `H̃` (`isRhoCoverSmoothOn_wallExtension`), equal to `F_f`
on the regular set (`wallExtension_eq`), with finite weighted seminorms on `H̃`
(`weightedNorm_wallExtension_le`), and compactly supported when `f` is
(`hasCompactSupport_wallExtension`).

## Auxiliary results

`rhoCoverExtend_zero`, `rhoCoverDerivative_zero`, `isRhoCoverSmoothOn_zero`: the zero function on
the ρ-cover, its derivatives, and its smoothness.
