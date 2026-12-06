# Comparing presentations of intertwining families

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, compares
rational presentations of intertwining families on the block principal series of `GL_N(F)`. Its
main result `num_ne_zero_of_relation` transfers nonvanishing at one point `s` from the value of an
unnormalized presentation to the numerator of a presentation related to another unnormalized
presentation by scalar regular functions. The point `s` may lie outside the region where the
integrals converge. The comparison is the identity theorem for holomorphic functions of several
variables, applied to the compact-chart numerators of the presentations.

## Entire families of vectors

- `IsEntireFamily g`, for `g : ℂ^ι → W` with `W` a complex vector space, says that `t ↦ ℓ(g t)` is
  entire (`AnalyticOnNhd ℂ … Set.univ`) for every linear functional `ℓ` on `W`. It is a notion of
  this module, used only to formulate the identity theorem below for vector-valued families
  without a topology on `W`.
- `IsEntireFamily.sub`, `IsEntireFamily.smul` (by an entire scalar function) and
  `isEntireFamily_sum_smul` (a finite sum `∑ a_i(t) v_i` with entire `a_i` and fixed vectors
  `v_i`) are the closure properties used below.
- `IsEntireFamily.eq_zero`: an entire family vanishing on a nonempty open set `U` vanishes
  everywhere. For each `ℓ`, the function `ℓ ∘ g` vanishes near a point of `U`, hence on the
  connected space `ℂ^ι` (Mathlib's
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`). A vector annihilated by every
  linear functional is zero (`Module.forall_dual_apply_eq_zero_iff`).

## Compact-chart numerators

- `isEntireFamily_chartNumerator`: for a `RationalFamily` `P` and a fixed vector `φ` of the
  compact chart (functions on `K = GL_N(𝒪)`), `t ↦ P.chartNumerator (parameterPoint T t) φ` is
  entire. By the polynomiality field `chartNumerator_polynomial` it is a finite sum
  `∑ b_i(t) v_i` of regular functions `b_i` times fixed vectors, and regular functions are entire
  in `t` (`analyticOnNhd_regularEval`).
- `eq_zero_of_compactRestriction_eq_zero`: an element of `I(π, s)` whose restriction to `K`
  vanishes is zero, by the Iwasawa decomposition `GL_N(F) = P K`
  (`exists_parabolic_mul_maximalCompact`) and the `P`-equivariance of induced functions
  (`inducedEval_parabolic_mul`).

## Uniqueness of the integral and the comparison

- `IsIntertwiningIntegral.unique`: at a fixed `s`, two intertwining maps that are both the
  standard intertwining integral are equal. For each `f` and `x`, the functions
  `g ↦ (A f)(w_σ g)` and `g ↦ (A' f)(w_σ g)` represent the same weak integral, and representing
  functions are unique (`StandardIntertwining.HasIntegral.unique`, with a cofinal family of compact open subgroups of
  the Levi). Evaluating at `g = w_σ⁻¹ x` and cancelling the injective reindexing of the block
  tensor product gives `(A f)(x) = (A' f)(x)`.
- `isOpen_nonempty_gapRegion c`: the set of `t` with `Re(t_i - t_j) > c` for all inversions
  `(i, j)` of `σ` is open (a finite intersection of open half-spaces) and nonempty. It contains
  `t_i = -K·i` with `K = |c| + 1`, since `i < j` on an inversion, so
  `Re(t_i - t_j) = K(j - i) ≥ K > c`.
- `num_ne_zero_of_relation`: let `P₀`, `P₁` be unnormalized presentations
  (`IsUnnormalizedPresentation μ σ π`) and `P` a rational presentation with
  `(a(t) · den₀(t)) • P.num(t) = (den(t) · b(t)) • P₀.num(t)` for all `t`, for regular
  functions `a`, `b`. If `P` is regular at `s`, `b(s) ≠ 0` and the value
  `den₁(s)⁻¹ • P₁.num(s)` is nonzero, then `P.num(s) ≠ 0`.

  Proof. Let `c₀`, `c₁` be the gap constants of `P₀`, `P₁` and `R` the gap region for
  `max c₀ c₁`. On `R` both presentations are regular and their values are the standard integral,
  hence equal (`IsIntertwiningIntegral.unique`). Writing `P_k.num = den_k • value` and cancelling
  `den₀(t) ≠ 0` turns the relation into
  `(a(t) · den₁(t)) • P.num(t) = (den(t) · b(t)) • P₁.num(t)` for `t ∈ R`. Fix `f ∈ I(π, s)` with
  restriction `φ` to `K`, and consider the family
  `g(t) = (a(t) den₁(t)) • P.chartNumerator(t)(φ) - (den(t) b(t)) • P₁.chartNumerator(t)(φ)`.
  It is entire. For `t ∈ R` it vanishes: extend `f` to `f_t ∈ I(π, t)` with the same restriction
  to `K` (`extendParameter`, `compactRestriction_extendParameter`). The chart fields of `P` and
  `P₁` identify the chart numerators with the restrictions of `P.num(t) f_t` and
  `P₁.num(t) f_t`, which satisfy the relation above. By `IsEntireFamily.eq_zero`, `g(s) = 0`. If
  `P.num(s) = 0`, the first term of `g(s)` is the restriction of `P.num(s) f = 0`. Since
  `den(s) b(s) ≠ 0`, the restriction of `P₁.num(s) f` to `K` is zero, so `P₁.num(s) f = 0`. As
  `f` was arbitrary, `P₁.num(s) = 0` and the value `den₁(s)⁻¹ • P₁.num(s)` is zero, a
  contradiction.
