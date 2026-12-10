# Continuous covariant functions lie in the space of the induced representation

The module `Langlands.Representation.RealReductive.InductionSmoothing` works with a linear real
reductive group `R : RealReductiveGroup 𝔸 G`, its maximal compact subgroup `K = R.maximalCompact`
with normalized Haar measure `dk = R.maximalCompactHaar`, a parabolic pair `P : ParabolicPair R`,
a Hilbert representation `σ` of `M = P.zeroLeviSubgroup` on `E = σ.Space` and `ν ∈ 𝔞*_ℂ`
(`P.ComplexDual`).

In Knapp 1986, *Representation Theory of Semisimple Groups*, Ch. VII, §1, printed p. 168, for a
linear connected reductive group and an irreducible unitary `σ`, the induced picture starts from
the continuous functions `F : G → E` with `F(x m a n) = e^{-(ν + ρ) log a} σ(m)⁻¹ F(x)`, with the
norm `‖F‖² = ∫_K ‖F(k)‖² dk` of (7.2); the representation space is their completion.

The Library's formulation (module `Induction`) starts instead from the smooth vectors
`P.normalizedInductionSmooth σ ν`: the functions `F : G → E` with the same covariance that are
smooth along the one-parameter subgroups `t ↦ exp (t X)`. It allows every Hilbert
representation `σ` of `M`, and its representation space `P.normalizedInductionSpace σ ν` is the
closure in `L²(K, E)` of the restrictions of the smooth vectors to `K`. The main result of the
module, `toLp_mem_normalizedInductionSpace`, is that the class in `L²(K, E)` of every
continuous `ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` for `k ∈ K`, `m ∈ K ∩ M`
(`P.IsCompactCovariant σ ψ`, module `InductionExtension`) lies in this space.

## Smoothing kernels (abstract part)

The section `Kernel` works with a topological group `G`, a normed `ℝ`-algebra `A`, a map
`ι : G → A` and a real normed space `E`. The hypotheses of the results are as follows.

- The bounds, integrability, continuity and differentiability results (`continuous_apply`,
  `exists_bound`, `IsSmoothingKernel.integrable`, `continuous_kernelIntegral`,
  `hasDerivAt_kernelIntegral`, `isSmoothAlong_kernelIntegral`) assume that `ι` is continuous and
  that the integrated function `f : G → E` is continuous (hypotheses `hιc` and `hf`); all but
  `continuous_apply` also assume `ι (g h) = ι g * ι h` (hypothesis `hι`). Continuity of `f`
  (with that of `ι` and of `Θ`) is the input to the integrability and domination arguments;
  without it the integrands need not be integrable and the conclusions can fail.
- `kernelIntegral` is Mathlib's Bochner integral, which is total: its value is `0` when `E` is
  not complete, and also when the integrand is not integrable. The results allow any real normed
  space `E`. They carry the analytic meaning of a smoothing integral for complete `E`, such as
  the Hilbert space `σ.Space` of the application; for incomplete `E` the continuity and
  derivative statements concern the zero map.
- `kernelIntegral_mul` also assumes `ι (g h) = ι g * ι h` (hypothesis `hι`), but no continuity.
- In the measure-theoretic results `G` carries its Borel σ-algebra (`BorelSpace G`) and a
  measure `μ`. `IsSmoothingKernel.integrable`, `continuous_kernelIntegral`,
  `hasDerivAt_kernelIntegral` and `isSmoothAlong_kernelIntegral` moreover take `G` Hausdorff
  and second countable and `μ` finite on compact sets; `integrable_indicator_const_of_isCompact`
  takes `G` Hausdorff and `μ` finite on compact sets; `kernelIntegral_mul` takes `μ` left
  invariant; `norm_integral_smul_sub_le` uses only the group and measurable structures.

Definitions:

- `IsSmoothingKernel ι Θ` for `Θ : A × A → ℝ`: `Θ` is `C^∞` and there is a closed `S ⊆ A`
  with `ι⁻¹(S)` compact such that `Θ (a, b) ≠ 0` implies `a b ∈ S`.
- `kernelDerivative x Θ (a, b) = dΘ_{(a, b)} (a x, 0)`: Mathlib's total Fréchet derivative
  `fderiv ℝ Θ (a, b)` applied to `(a x, 0)`, which is `0` where `Θ` is not differentiable.
  When `A` is complete and `Θ` is Fréchet differentiable at `(a, b)` (every smoothing kernel
  is), this is the derivative at `t = 0` of `t ↦ Θ (a exp (t x), b)` (the form in which
  `hasDerivAt_kernelIntegral` uses it).
  `kernelWord x w Θ` iterates it along a word `w` in an index type, with `x` a family of
  elements of `A`.
- `kernelIntegral μ ι Θ f g = ∫ Θ (ι g, ι z) • f z dμ(z)`, Mathlib's total Bochner integral:
  `0` when `E` is incomplete or `z ↦ Θ (ι g, ι z) • f z` is not integrable, and the usual
  integral for complete `E` and integrable integrands (as in `IsSmoothingKernel.integrable`).

Results:

- `IsSmoothingKernel.derivative`, `IsSmoothingKernel.word`: the class is stable under
  `kernelDerivative`, with the same set `S`. The derivative is smooth because `Θ` is; it
  vanishes at `(a, b)` with `a b ∉ S` because `{(a, b) | a b ∉ S}` is open and `Θ` vanishes
  on it, so `Θ` is locally zero there.
- `IsSmoothingKernel.continuous_apply`: `z ↦ Θ (a, ι z) • f z` is continuous for continuous
  `ι` and `f`.
- `IsSmoothingKernel.exists_bound` (continuous multiplicative `ι`, continuous `f`): for `g`
  in a compact `Γ`, `‖Θ (ι g, ι z) • f z‖` is bounded by `C · 1_Z(z)` with
  `Z = Γ⁻¹ · ι⁻¹(S)` compact; `C` bounds the continuous integrand on the compact set `Γ × Z`.
- `integrable_indicator_const_of_isCompact`, `IsSmoothingKernel.integrable`: the indicator of a
  compact set times a constant is integrable (a compact set is closed in the Hausdorff space
  `G`, hence Borel measurable, and has finite measure); hence, for continuous multiplicative
  `ι` and continuous `f`, so are the integrands, which are continuous and dominated by such an
  indicator.
- `continuous_kernelIntegral` (for locally compact `G`, continuous multiplicative `ι` and
  continuous `f`): `kernelIntegral μ ι Θ f` is continuous, by continuity under the integral
  sign (`continuousAt_of_dominated`) with the bound of `exists_bound` on a compact
  neighbourhood.
- `hasDerivAt_kernelIntegral` (for complete `A`, continuous multiplicative `ι` and continuous
  `f`): if `γ : Multiplicative ℝ →* G` is continuous and `ι (γ t) = exp (t x)`, then
  `t ↦ kernelIntegral μ ι Θ f (g γ(t))` has derivative
  `kernelIntegral μ ι (kernelDerivative x Θ) f g` at `0`. Since
  `ι (g γ(s)) = ι g exp (s x)` has derivative `ι g exp (t x) x` at `t`, the chain rule gives
  the derivative of the integrand; differentiation under the integral sign
  (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) uses the bound of `exists_bound` for the
  derivative kernel on `Γ = g γ([-1, 1])`.
- `isSmoothAlong_kernelIntegral` (for complete `A`, locally compact `G`, continuous
  multiplicative `ι` and continuous `f`): for a family `γ i` of such one-parameter subgroups
  with `ι (γ i t) = exp (t x i)`, `kernelIntegral μ ι Θ f` is smooth along the `γ i`
  (`IsSmoothAlong`, module `SmoothInduction`), with the family of derivatives
  `w ↦ kernelIntegral μ ι (kernelWord x w Θ) f`.
- `kernelIntegral_mul` (for a multiplicative map `ι` and a left-invariant measure `μ`): the
  kernel `Θ (a, b) = φ (a b)` gives the left convolution,
  `kernelIntegral μ ι Θ (z ↦ F₀ z⁻¹) g = ∫ φ (ι y) • F₀ (y⁻¹ g) dμ(y)`: by multiplicativity
  `φ (ι g ι z) = φ (ι (g z))`, and the left invariance of `μ` allows the substitution
  `y = g z`.
- `norm_integral_smul_sub_le` (for complete `E`): for `κ ≥ 0` integrable with `∫ κ dμ = 1`
  and `y ↦ κ y • F₀ (y⁻¹ g)` (Bochner) integrable, if `‖F₀ (y⁻¹ g) - F₀ g‖ ≤ ε` whenever
  `κ y ≠ 0`, then `‖∫ κ y • F₀ (y⁻¹ g) dμ(y) - F₀ g‖ ≤ ε`. In the application the weighted
  integrand is continuous with compact support, hence integrable.

## The induced picture

- `RealReductiveGroup.isCompact_preimage_coe_toUnits`: the preimage in `G` of a compact set of
  units of `𝔸` under `g ↦ R.toUnits g` is compact (`Units.val` is an open embedding and
  `R.toUnits` a closed embedding).
- `ParabolicPair.mul_exp_mul_mem_inducingSubgroup`: `m exp X n ∈ Z_G(A) N`
  (`P.inducingSubgroup`) for `m ∈ M`, `X ∈ 𝔞`, `n ∈ N`.
- `ParabolicPair.inducingRep_inv_mul_exp_mul`: the inducing representation at `(m exp X n)⁻¹` is
  `e^{-(ν + ρ)(X)} σ(m)⁻¹`.
- `ParabolicPair.mem_normalizedInductionSmooth_of_covariant`: a function `F : G → E` smooth
  along the one-parameter subgroups `t ↦ exp (t X)` with `F(g s) = (σ ⊗ e^{ν + ρ})(s)⁻¹ F(g)`
  for `s ∈ Z_G(A) N` (`P.inducingRep σ ν`) belongs to `P.normalizedInductionSmooth σ ν`.
- `ParabolicPair.toLp_mem_normalizedInductionSpace`: the main result above.

### Proof of the main result

Let `F₀ = P.compactExtension σ ν ψ` be the extension of `ψ` to `G` with
`F₀(g s) = (σ ⊗ e^{ν + ρ})(s)⁻¹ F₀(g)` for `s ∈ Z_G(A) N` (module `InductionExtension`); it is
continuous and restricts to `ψ` on `K`. Take `μ` a Haar measure on `G` and `ι g = R.toUnits g`,
and give `𝔸` its normed algebra structure (`moduleNormedRing`). Given `ε > 0`:

1. By compactness of `K` and continuity of `(y, k) ↦ F₀ (y⁻¹ k) - F₀ k`, there is a
   neighbourhood of `1` in `G` on which `‖F₀ (y⁻¹ k) - F₀ k‖ < ε / 2` for all `k ∈ K`; since `ι`
   is an embedding with `ι 1 = 1`, it is the preimage of a neighbourhood `U` of `1` in `𝔸`.
2. A smooth function `φ ≥ 0` on `𝔸` with `φ (1) = 1` and compact support inside
   `U ∩ ball(1, 1/2)` (`exists_contDiff_tsupport_subset`). Its support consists of units, so
   `κ = φ ∘ ι` has compact support in `G`, and `c = ∫ κ dμ > 0`.
3. `Θ (a, b) = c⁻¹ φ (a b)` is a smoothing kernel with `S = tsupport φ`, and
   `F = kernelIntegral μ ι Θ (z ↦ F₀ z⁻¹)` equals `g ↦ ∫ c⁻¹ κ(y) F₀ (y⁻¹ g) dμ(y)`
   (`kernelIntegral_mul`). This formula shows `F(g s) = (σ ⊗ e^{ν + ρ})(s)⁻¹ F(g)` (the bounded
   operator commutes with the integral), and `isSmoothAlong_kernelIntegral` gives smoothness
   along `t ↦ exp (t X)`, so `F` is a smooth vector.
4. `norm_integral_smul_sub_le` gives `‖F k - ψ k‖ ≤ ε / 2` for `k ∈ K`. As `dk` is a
   probability measure, the map `C(K, E) → L²(K, E)` has norm at most `1`
   (`ContinuousMap.toLp_norm_le`), so the class of `ψ` is within `ε / 2 < ε` of the class of
   the restriction of `F`.
