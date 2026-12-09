# Test functions and traces on `G` and on `⁰G`

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group of inner type
(`hR : R.IsInnerType`), `R₀ = R.zeroReductive hR` the real reductive group on `⁰G`, and
`χ : A_G →* ℂˣ` a character of the split component `A_G = R.splitComponent` with
`a ↦ (χ a : ℂ)` continuous. `TestFunction R χ` (module
`Langlands.Representation.RealReductive.SplitComponent`) consists of the functions `f : G → ℂ`
that are smooth for the exponential charts of `R`, have compact support on `⁰G`, and satisfy
`f(a g) = χ(a) f(g)` for `a ∈ A_G`. This module proves clause (c) of
`CompactCentreTraceTransferStatement` (module
`Langlands.Representation.RealReductive.CompactCentreTraceTransfer`): restriction to `⁰G` is a
bijection from `TestFunction R χ` onto `TestFunction R₀ 1` and preserves traces over `⁰G`. The
bijection follows from the construction `f(m a) = χ(a) φ(m)` below, and the trace equivalence
from a change of variables along the inclusion `R₀.zeroGroup → ⁰G`.

The pairing of test functions covariant by `χ` with representations having the inverse
character is a convention of the literature. Clozel–Delorme 1985, last remark, printed p. 387,
use it for the full non-compact centre of a real reductive group, with `χ` and `χ⁻¹`
exchanged. Kottwitz 1992, §4, (4.1), printed p. 660, uses it for `A_G(ℝ)⁰` in an adelic trace
formula. Neither source states the bijection or the trace equivalence of this module.

## Contents

- `contDiff_of_continuous_of_map_add`: a continuous function `ψ : E → ℂ` on a
  finite-dimensional real normed space with `ψ 0 = 1` and `ψ (x + y) = ψ x ψ y` is smooth.
- In the namespace `Langlands.RealReductive.RealReductiveGroup`:
  - `splitCharacterExp χ : R.lieSplitComponent → ℂ`, `Z ↦ χ(exp Z)`, and
    `contDiff_splitCharacterExp`: it is smooth.
  - `contMDiff_restrict`: the restriction to `⁰G` of a function on `G` smooth for the
    exponential charts of `R` is smooth for the exponential charts of `R₀`.
  - `restrict_mem_testFunction`: the restriction of `f ∈ TestFunction R χ` to `⁰G` lies in
    `TestFunction R₀ 1`.
  - `extendTestFunction hR χ φ : G → ℂ`, `g ↦ χ(a) φ(m)` for `g = m a` with `m ∈ ⁰G`,
    `a ∈ A_G`, and `extendTestFunction_restrict`: its restriction to `⁰G` is `φ`.
  - `mul_exp_eq_mul`: `g exp Y = (m exp₀(P₀ Y)) (a exp(P_a Y))` for `g = m a`, where
    `P₀ = lieZeroProjection hR` and `P_a = lieSplitProjection` (module
    `Langlands.Representation.RealReductive.ZeroGroupLieAlgebra`); and
    `extendTestFunction_mul_exp`, the resulting formula
    `extendTestFunction (g exp Y) = χ(a) χ(exp (P_a Y)) φ(m exp₀(P₀ Y))`.
  - `contMDiff_extendTestFunction` and `extendTestFunction_mem_testFunction`: for
    `φ ∈ TestFunction R₀ 1`, the extension lies in `TestFunction R χ`.
  - `eq_of_restrict_eq`: two elements of `TestFunction R χ` with the same restriction to `⁰G`
    are equal.
  - `existsUnique_restrict_eq`: every `φ ∈ TestFunction R₀ 1` is the restriction of exactly one
    `f ∈ TestFunction R χ`.
  - `hasTraceOn_restrict_iff`: let `R.zeroGroup` and `R₀.zeroGroup` carry measurable
    structures that are Borel (`MeasurableSpace` with `BorelSpace`). For a Hilbert
    representation `π` of `G`, a measure `μ₀` on `R₀.zeroGroup`, `f : G → ℂ` and `c : ℂ`, `π`
    has trace `c` at `f` over `⁰G` for `μ₀.map Subtype.val` if and only if `π|⁰G` has trace `c`
    at `f|⁰G` over `R₀.zeroGroup` for `μ₀`.

## Proofs

**Smooth characters.** Along each vector `b i` of a basis of `E`, `t ↦ ψ(t b i)` is a
continuous homomorphism `ℝ → ℂˣ`, hence `t ↦ exp (c_i t)`
(`Langlands.ContinuousCharacterReal.exists_eq_exp`). Multiplicativity gives
`ψ(y) = ∏ exp (c_i y_i)` in the coordinates of `y`, a smooth function. Applied to
`Z ↦ χ(exp Z)` on `𝔞_G`, which is additive-to-multiplicative because elements of `𝔞_G`
commute (`R.exp_add_of_commute`, `commute_of_mem_lieSplitComponent`), this gives
`contDiff_splitCharacterExp`.

**Restriction.** Smoothness for exponential charts is tested by
`contMDiffAt_iff_contDiffAt_mul_exp` (module
`Langlands.Representation.RealReductive.OrbitDirectionalSmooth`): `f` is smooth at `g` if and only
if `Y ↦ f(g exp Y)` is smooth at `0`. For `m ∈ ⁰G`,
`Y₀ ↦ f(m exp₀ Y₀) = f(m exp (ι Y₀))` (`coe_exp_zeroReductive`) is the composite of
`Y ↦ f(m exp Y)` with the linear inclusion `ι = zeroLieInclusion hR`. Compact support on
`R₀.zeroGroup` is transported from `⁰G` along the homeomorphism `zeroGroupHomeomorph`. The
covariance condition is over `R₀.splitComponent`, which is trivial
(`zeroReductive_splitComponent`, module
`Langlands.Representation.RealReductive.ZeroReductiveInnerType`).

**Extension.** `extendTestFunction` restricts to `φ` because the projections of `m ∈ ⁰G` are
`m` and `1`. For `mul_exp_eq_mul`, `Y = ι(P₀ Y) + P_a Y` (`zeroLieInclusion_lieZeroProjection_add`)
with `P_a Y` central in `𝔤`, so `exp Y = exp (ι(P₀ Y)) exp (P_a Y)`, and `a ∈ A_G` commutes with
`exp (ι(P₀ Y))` because `A_G` is central. Since the projections `G → ⁰G` and `G → A_G` are
homomorphisms, `extendTestFunction_mul_exp` follows. The right-hand side is smooth in `Y`: a
constant times `splitCharacterExp χ ∘ P_a` times `Y₀ ↦ φ(m exp₀ Y₀)` composed with the linear
map `P₀`, and the last factor is smooth at `0` by smoothness of `φ` at `m`. Compact support on
`⁰G` is that of `φ` transported back along `zeroGroupHomeomorph`, and covariance
`f(a g) = χ(a) f(g)` follows from the projections of `a g` being `zeroProjection g` and
`a · splitProjection g`.

**Uniqueness.** For `f ∈ TestFunction R χ` and `g = a m`, `f(g) = χ(a) f(m)`
(`splitProjection_mul_zeroProjection` and covariance), so `f` is determined by its values on
`⁰G`.

**Traces.** `HasTraceOn` asks for a trace-class operator `T` of trace `c` that is the integrated
operator `x ↦ ∫ f(h) π(h) x dμ(h)`, with integrable integrands. For the Borel structures on
`R₀.zeroGroup` and `⁰G`, the inclusion `R₀.zeroGroup → ⁰G` is a measurable embedding
(`measurableEmbedding_zeroGroup_val`, module
`Langlands.Representation.RealReductive.ZeroReductiveProjection`): it is a homeomorphism onto
`⁰G`, hence a measurable equivalence for Borel structures. So integrability and the
integral for `μ₀.map Subtype.val` are those of the pulled-back integrand for `μ₀`
(`MeasurableEmbedding.integrable_map_iff`, `MeasurableEmbedding.integral_map`), and an element of
`R₀.zeroGroup` acts in `π|⁰G` as its image in `G` acts in `π`.
