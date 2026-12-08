# The induction step of detection by cuspidal components, from three inputs

Module `Langlands.Covering.KazhdanPatterson.KPBlockConstantTermCuspidalStepInputs`, namespace
`Langlands.KazhdanPatterson`.

The module defines the block logarithmic height `blockLogHeight` and the test functions
`kpConstantTermTest` on the adelic cover of a Kazhdan–Patterson cocycle datum, states three
propositions about these test functions, and proves

`kpBlockConstantTermCuspidalStep_of_inputs :
KPConstantTermTestCuspidalStatement.{u, w} → KPConstantTermTestDecayStatement.{u, w} →
KPConstantTermTestUnfoldingStatement.{u, w} → KPBlockConstantTermCuspidalStepStatement.{u, w}`.

The target `KPBlockConstantTermCuspidalStepStatement` (module
`Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportStepReduction`) is the induction step
of Mœglin–Waldspurger's Proposition I.3.4: for a smooth metaplectic form `φ` and a block shape `P`
other than the Borel shape, if the constant terms `blockConstantTerm U Q φ` vanish for all block
shapes `Q` with `P.cuts ⊂ Q.cuts` and the cuspidal component of `φ` along `P` vanishes
(`KPHasVanishingCuspidalComponent`), then `blockConstantTerm U P φ = 0`. The three input
propositions are defined in this module and are not proved in it.

## Setting

The data are those of `KPBorelCuspidalSupportDetectionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction`): a number field `K`
with compact adele quotient, `n` with `NeZero n`, a rank `r`, a finite commutative group `A` with
`a ^ n = 1` for all `a` (`hA`), a Kazhdan–Patterson restricted-product cocycle datum `D`, the
hypotheses `hOpen` and `hπ` on the local extensions, a lift `σ : GL_r(K) →* E` of the rational
points (`hσ`) and a character `ε : A →* ℂˣ`. Here `E = D.cocycle.Extension` carries the topology
`D.adelicTopology`, `p = kpNumberFieldAdelicProjection D : E →* GL_r(𝔸_K)`, and
`U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`. For a block shape `P`, write
`φ_P = blockConstantTerm U P φ` (module `Langlands.Covering.GenuineBlockConstantTerm`).

## Definitions

- `blockLogHeight P g : Fin P.length → ℝ`, for `g ∈ GL_r(𝔸_K)`: its coordinate `j` is
  `∑_{i < P.size j} log ‖iwasawaNorm K r (P.index j i) g‖`, where
  `PrimitiveAdelicHeight.iwasawaNorm K r i g` (module `Langlands.Global.AdelicGLIwasawaWeights`) is
  the idele norm of the diagonal entry `i` of the upper triangular factor `b` of an Iwasawa
  factorization `g = b k` with `k` in the standard maximal compact subgroup, and `P.index j`
  enumerates the coordinates of block `j`. So the coordinate `j` is `log |det b_j|_𝔸` for the
  diagonal block `b_j` of `b`.
- `kpConstantTermTest D hOpen hπ hA σ hσ P φ b : E → ℂ`, for a cutoff
  `b : (Fin P.length → ℝ) → ℝ`, is `e ↦ conj (φ_P e) * b (blockLogHeight P (p e))`.

Mathematically, `blockLogHeight P` is the Harish-Chandra map `H_P = log_M ∘ m_P` of the standard
block parabolic subgroup `P = M_P N_P`, written in the coordinates `log |det m_j|_𝔸`
(Mœglin–Waldspurger, I.1.4, printed p. 7, where `m_P(u m k) = M¹ m`): if `g = q k` with `q ∈ P(𝔸_K)` and `k` in
the standard maximal compact subgroup, then its coordinate `j` is `log |det m_j|_𝔸` for the
diagonal block `m_j` of `q`, since two factorizations differ by an element of `P(𝔸_K) ∩ K`, on
which these norms are `1`. Hence `H_P(q g) = H_P(q) + H_P(g)` for `q ∈ P(𝔸_K)`; by the product
formula `H_P` is left invariant under `P(K)`, and it is left invariant under `N_P(𝔸_K)`. The test
function `conj(φ_P) · b(H_P)` is a continuous-cutoff analogue of the tests in the proof of
Mœglin–Waldspurger I.3.4, which pair a cuspidal function on `M_P` with a compactly supported
factor in the `A_P` direction. It is compactly supported in the `A_P` direction when `b` has
compact support, and cuspidal on `M_P` when the constant terms along the strictly smaller standard
parabolic subgroups vanish. It is not one of the data of Mœglin–Waldspurger II.1.10: there the
datum is a Paley–Wiener function (with smooth profile) times a cuspidal family with a fixed
central character, whereas `b` here is only continuous and `φ_P` need not have a central
character. This module does not prove these properties of `blockLogHeight`; they belong to the
inputs below.

## The three inputs

All three quantify over the data of the setting, `φ : E → ℂ`, a block shape `P` and a cutoff
`b : (Fin P.length → ℝ) → ℝ`, and assume `IsKPSmoothMetaplecticForm D σ ε φ` and that `b` is
continuous. Write `χ_b = kpConstantTermTest D hOpen hπ hA σ hσ P φ b`. The measure statements use
the Borel σ-algebra of `E`, and the majorant condition for a measure `μ` and a set `F` is the one
of `KPHasVanishingCuspidalComponent`: for every `N : ℕ`,

`∫⁻ g in F, ENNReal.ofReal (height (p g) ^ N) * ∑' c : RationalParabolicCosets K P,
‖χ_b (σ (Quotient.out c) * g)‖ₑ ∂μ < ∞`,

with `height = AdelicMatrixHeight.height K r`.

1. `KPConstantTermTestCuspidalStatement`: if `φ_Q = 0` for every block shape `Q` with
   `P.cuts ⊂ Q.cuts`, then `IsKPCuspidalTest D hOpen hπ hA σ hσ P χ_b`.
2. `KPConstantTermTestDecayStatement`: if `φ_Q = 0` for every block shape `Q` with
   `P.cuts ⊂ Q.cuts` and `b` has compact support, then there are a measure `μ` with
   `μ.IsHaarMeasure` and a set `F` with `IsFundamentalDomain σ.range F μ` that satisfy the
   majorant condition.
3. `KPConstantTermTestUnfoldingStatement`: if `b` has compact support and `0 ≤ b`,
   `IsKPCuspidalTest D hOpen hπ hA σ hσ P χ_b` holds, `μ` is a Haar measure, `F` is a fundamental
   domain of `σ.range` for `μ`, the majorant condition holds, and
   `∫ g in F, φ g * genuineEisensteinSeries σ P χ_b g ∂μ = 0`, then
   `φ_P e * b (blockLogHeight P (p e)) = 0` for every `e`.

### Origin

These are the three ingredients of the case of the group in Mœglin–Waldspurger's proof of
Proposition I.3.4 (*Spectral decomposition and Eisenstein series*, 1995, pp. 45–46), transported
to the Levi subgroup `M_P`. If the constant terms along all standard parabolic subgroups strictly
contained in `P` vanish, then `φ_P` is a cuspidal function on `M_P` (input 1, for the test
function built from it). The pairing of `φ` with the pseudo-Eisenstein series of `χ_b` unfolds to
`∫_{P(K) N_P(𝔸_K) \ E} φ_P · conj(φ_P) · b(H_P)`, an integral of a nonnegative continuous function,
which vanishes only if `|φ_P|² b(H_P)` vanishes identically (input 3).

Input 2 is a separate analytic estimate. It asks for finite height moments of all orders, over a
fundamental domain, of the absolute majorant `∑_c |χ_b(σ c g)|`, for every continuous compactly
supported cutoff `b`; this is not a consequence of the cited results in their stated scope. As
motivation only: the corollary of I.2.12 (printed pp. 34–35) shows that smooth, `K`-finite functions
of uniform moderate growth whose proper constant terms vanish are rapidly decreasing on a Siegel
domain of their own quotient, and I.2.18 applies this to cuspidal forms; II.1.10 (printed
pp. 95–96) proves absolute convergence, uniformly on compact sets, of pseudo-Eisenstein series of
Paley–Wiener data with a cuspidal family of fixed central character, and rapid decrease of the
summed series. Neither statement covers the absolute majorant of `χ_b`: the cutoff `b` is only
continuous, `φ_P` is not assumed `K`-finite or to have a central character, and the condition
weights the series by the height on a fundamental domain of `E`. Already for the trivial cover of
`GL₁` over `ℚ`, `φ = 1` and the tent profile `b(x) = max(0, 1 - |x|)`, the function `χ_b` has no
central character, so it is not a datum of II.1.10.

Input 2 asserts the majorant condition for some Haar measure and some fundamental domain only:
the height factor is not invariant under the rational points, so the condition depends on the
fundamental domain; the expected choice is a fundamental domain contained in a Siegel domain.

## Proof of `kpBlockConstantTermCuspidalStep_of_inputs`

`exists_bump_eq_one x₀` gives, for `x₀ ∈ ℝ^k`, the function `x ↦ max 0 (1 - dist x x₀)`: it is
continuous, nonnegative, supported in the closed ball of radius `1` about `x₀` (compact), and
equal to `1` at `x₀`.

Let `φ`, `P` satisfy the hypotheses of the step and suppose `φ_P e₀ ≠ 0`. Take the bump `b` at
`x₀ = blockLogHeight P (p e₀)`. Input 1 makes `χ_b` a cuspidal test function along `P`; input 2
gives a Haar measure `μ` and a fundamental domain `F` satisfying the majorant condition. The
vanishing cuspidal component of `φ` along `P`, applied to `μ`, `F` and `χ_b`, gives
`∫ g in F, φ g * genuineEisensteinSeries σ P χ_b g ∂μ = 0`. Input 3 then gives
`φ_P e₀ * b x₀ = 0`, and `b x₀ = 1`, a contradiction. Hence `φ_P = 0`. The hypothesis that `P`
is not the Borel shape is not used.
