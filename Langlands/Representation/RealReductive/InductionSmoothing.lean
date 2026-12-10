import Langlands.Representation.RealReductive.InductionDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Continuous covariant functions lie in the space of the induced representation

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact subgroup
`K = R.maximalCompact` and normalized Haar measure `dk = R.maximalCompactHaar`, let
`P : ParabolicPair R` be a parabolic pair, `σ` a Hilbert representation of
`M = P.zeroLeviSubgroup` on `E = σ.Space` and `ν ∈ 𝔞*_ℂ`.

In Knapp 1986, Ch. VII, §1, printed p. 168, for a linear connected reductive group and an
irreducible unitary `σ`, the induced picture starts from the continuous functions `F : G → E`
with `F(x m a n) = e^{-(ν + ρ) log a} σ(m)⁻¹ F(x)`, with the norm `‖F‖² = ∫_K ‖F(k)‖² dk`
of (7.2), and the representation space is their completion. The Library's formulation (module
`Induction`) starts instead from the functions with this covariance that are smooth along the
one-parameter subgroups `t ↦ exp (t X)` (`P.normalizedInductionSmooth σ ν`), allows every
Hilbert representation `σ` of `M`, and takes as representation space
`P.normalizedInductionSpace σ ν` the closure in `L²(K, E)` of their restrictions to `K`.

The main result, `toLp_mem_normalizedInductionSpace`, says that the class of every continuous
`ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` for `k ∈ K`, `m ∈ K ∩ M` (`P.IsCompactCovariant σ ψ`)
lies in this space. The proof smooths the extension `F₀ = P.compactExtension σ ν ψ` of `ψ` to
`G` (module `InductionExtension`) by left convolution with a bump function: for `φ` smooth on
`𝔸`, supported near `1`, with `c = ∫_G φ(y) dy > 0` for a Haar measure `dy` of `G` (here
`y` is viewed in `𝔸`),
`F(g) = c⁻¹ ∫_G φ(y) F₀(y⁻¹ g) dy` is again covariant under `Z_G(A) N` (left convolution
commutes with right translations), is smooth along the one-parameter subgroups `t ↦ exp (t X)`
(differentiation under the integral sign), and is uniformly close to `F₀` on `K` when `φ` is
supported in a small enough neighbourhood of `1` (uniform continuity of `F₀` on the compact
set `K`). Since `‖f‖_{L²(K)} ≤ ‖f‖_∞` for the probability measure `dk`, the class of `ψ` lies
in the closure of the restrictions of such `F`.

## Smoothing kernels

The differentiation under the integral sign is carried out for a general topological group `G`
with a continuous multiplicative map `ι : G → A` into a normed `ℝ`-algebra `A`; for `G` the map
is `g ↦ R.toUnits g ∈ 𝔸`. Writing the convolution as `g ↦ ∫ Θ(ι g, ι z) f(z) dz` with the
kernel `Θ(a, b) = c⁻¹ φ(a b)` and `f(z) = F₀(z⁻¹)` (`kernelIntegral_mul`), the right derivative
along `t ↦ γ(t)` with `ι(γ(t)) = exp(t x)`, for a complete algebra `A` and a smooth kernel
`Θ`, falls on the first variable of the kernel: it is the integral against
`kernelDerivative x Θ (a, b) = dΘ_{(a, b)}(a x, 0)`, Mathlib's total Fréchet derivative of `Θ`
applied to `(a x, 0)` (`hasDerivAt_kernelIntegral`). The class `IsSmoothingKernel` of
smooth kernels with `Θ(a, b) ≠ 0 ⇒ a b ∈ S`, for a closed `S` with compact preimage under `ι`,
is stable under `kernelDerivative`; this gives the integrable bounds needed and, by induction
on words, the smoothness of the convolution (`isSmoothAlong_kernelIntegral`). These results take
the integrated function `f` continuous, and the measure-theoretic ones a Hausdorff, second
countable group with its Borel σ-algebra and a measure finite on compact sets; continuity of `f`
is the input to the integrability and domination arguments.

`kernelIntegral` is Mathlib's Bochner integral, which is total: its value is `0` when the
target space `E` is not complete, and also when the integrand is not integrable. The abstract
results allow any real normed space `E`; they have the analytic meaning of a smoothing integral
for complete `E`, such as `σ.Space` in the application, while for incomplete `E` the continuity
and derivative statements concern the zero map.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set
open scoped ContDiff

universe u v w

namespace Langlands.RealReductive

/-! ## Smoothing kernels on a group embedded in a normed algebra -/

section Kernel

variable {G : Type*} [TopologicalSpace G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smoothing kernel for `ι : G → A`: a smooth `Θ : A × A → ℝ` with `Θ (a, b) ≠ 0` only if
`a b` lies in a closed set `S` whose preimage under `ι` is compact. -/
def IsSmoothingKernel (ι : G → A) (Θ : A × A → ℝ) : Prop :=
  ContDiff ℝ ∞ Θ ∧ ∃ S : Set A, IsClosed S ∧ IsCompact (ι ⁻¹' S) ∧
    ∀ p : A × A, Θ p ≠ 0 → p.1 * p.2 ∈ S

/-- Mathlib's total Fréchet derivative `fderiv ℝ Θ (a, b)` applied to `(a x, 0)`; it is `0`
where `Θ` is not differentiable. When `A` is complete and `Θ` is Fréchet differentiable at
`(a, b)` (as every smoothing kernel is), this is the derivative at `t = 0` of
`t ↦ Θ (a exp (t x), b)`, the derivative in the first variable along the right multiplication
by `exp (t x)`. -/
def kernelDerivative (x : A) (Θ : A × A → ℝ) (p : A × A) : ℝ :=
  fderiv ℝ Θ p (p.1 * x, 0)

/-- The iterated kernel derivatives along a word. -/
def kernelWord {ι' : Type*} (x : ι' → A) : List ι' → (A × A → ℝ) → A × A → ℝ
  | [], Θ => Θ
  | i :: w, Θ => kernelDerivative (x i) (kernelWord x w Θ)

variable {ι : G → A} {Θ : A × A → ℝ}

/-- The derivative of a smoothing kernel along `x` is again a smoothing kernel, with the same
support set `S`. -/
theorem IsSmoothingKernel.derivative (hΘ : IsSmoothingKernel ι Θ) (x : A) :
    IsSmoothingKernel ι (kernelDerivative x Θ) := by
  obtain ⟨hc, S, hS, hT, hsupp⟩ := hΘ
  refine ⟨?_, S, hS, hT, fun p hp => ?_⟩
  · exact (contDiff_infty_iff_fderiv.mp hc).2.clm_apply
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_const)
  · by_contra h
    apply hp
    have hO : IsOpen {q : A × A | q.1 * q.2 ∉ S} :=
      hS.isOpen_compl.preimage (continuous_fst.mul continuous_snd)
    have hz : Θ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hO.mem_nhds h] with q hq
      by_contra hq'
      exact hq (hsupp q hq')
    simp [kernelDerivative, hz.fderiv_eq]

/-- The iterated derivatives of a smoothing kernel along a word are smoothing kernels. -/
theorem IsSmoothingKernel.word {ι' : Type*} (hΘ : IsSmoothingKernel ι Θ) (x : ι' → A) :
    ∀ w : List ι', IsSmoothingKernel ι (kernelWord x w Θ)
  | [] => hΘ
  | i :: w => (hΘ.word x w).derivative (x i)

/-- For continuous `ι` and `f` and fixed `a`, the integrand `z ↦ Θ (a, ι z) f(z)` is
continuous. -/
theorem IsSmoothingKernel.continuous_apply (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ)
    {f : G → E} (hf : Continuous f) (a : A) : Continuous fun z => Θ (a, ι z) • f z :=
  (hΘ.1.continuous.comp (continuous_const.prodMk hιc)).smul hf

variable [Group G] [IsTopologicalGroup G]

/-- For continuous multiplicative `ι`, continuous `f` and `g` in a compact set `Γ`, the
integrands `z ↦ Θ (ι g, ι z) f(z)` are dominated by a constant times the indicator of one
compact set. -/
theorem IsSmoothingKernel.exists_bound (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ) {f : G → E} (hf : Continuous f)
    {Γ : Set G} (hΓ : IsCompact Γ) :
    ∃ Z : Set G, IsCompact Z ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ Γ, ∀ z, ‖Θ (ι g, ι z) • f z‖ ≤ Z.indicator (fun _ => C) z := by
  obtain ⟨hc, S, hS, hT, hsupp⟩ := hΘ
  set Z := (fun p : G × G => p.1⁻¹ * p.2) '' (Γ ×ˢ (ι ⁻¹' S)) with hZdef
  have hZ : IsCompact Z :=
    (hΓ.prod hT).image (continuous_fst.inv.mul continuous_snd)
  have hcont : Continuous fun p : G × G => ‖Θ (ι p.1, ι p.2) • f p.2‖ :=
    ((hc.continuous.comp ((hιc.comp continuous_fst).prodMk (hιc.comp continuous_snd))).smul
      (hf.comp continuous_snd)).norm
  obtain ⟨C, hC⟩ := (hΓ.prod hZ).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Z, hZ, max C 0, le_max_right _ _, fun g hg z => ?_⟩
  by_cases h : Θ (ι g, ι z) = 0
  · rw [h, zero_smul, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  · have hgz : g * z ∈ ι ⁻¹' S := by
      show ι (g * z) ∈ S
      rw [hι]
      exact hsupp _ h
    have hz : z ∈ Z := ⟨(g, g * z), ⟨hg, hgz⟩, by simp⟩
    rw [Set.indicator_of_mem hz]
    have := hC (g, z) ⟨hg, hz⟩
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- On a Hausdorff space with its Borel σ-algebra, a constant times the indicator of a compact
set is integrable for a measure that is finite on compact sets. -/
theorem integrable_indicator_const_of_isCompact {Z : Set G} (hZ : IsCompact Z) (C : ℝ) :
    Integrable (Z.indicator fun _ => C) μ :=
  (integrableOn_const (C := C) hZ.measure_lt_top.ne).integrable_indicator
    hZ.isClosed.measurableSet

/-- For continuous multiplicative `ι` and continuous `f`, the integrand of the smoothing
integral is integrable. -/
theorem IsSmoothingKernel.integrable (hι : ∀ g h, ι (g * h) = ι g * ι h) (hιc : Continuous ι)
    (hΘ : IsSmoothingKernel ι Θ) {f : G → E} (hf : Continuous f) (g : G) :
    Integrable (fun z => Θ (ι g, ι z) • f z) μ := by
  obtain ⟨Z, hZ, C, -, hC⟩ := hΘ.exists_bound hι hιc hf (isCompact_singleton (x := g))
  exact (integrable_indicator_const_of_isCompact μ hZ C).mono'
    (hΘ.continuous_apply hιc hf _).aestronglyMeasurable
    (Eventually.of_forall fun z => hC g rfl z)

/-- **The smoothing integral** `g ↦ ∫ Θ (ι g, ι z) f(z) dμ(z)`, Mathlib's (total) Bochner
integral: its value is `0` when `E` is not complete or `z ↦ Θ (ι g, ι z) f(z)` is not
integrable. For complete `E` and the integrable integrands of `IsSmoothingKernel.integrable`
it is the usual integral. -/
def kernelIntegral (ι : G → A) (Θ : A × A → ℝ) (f : G → E) (g : G) : E :=
  ∫ z, Θ (ι g, ι z) • f z ∂μ

/-- For continuous multiplicative `ι`, the smoothing integral of a continuous function `f` on a
locally compact group is continuous. -/
theorem continuous_kernelIntegral [LocallyCompactSpace G] (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ) {f : G → E} (hf : Continuous f) :
    Continuous (kernelIntegral μ ι Θ f) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds g₀
  obtain ⟨Z, hZ, C, -, hC⟩ := hΘ.exists_bound hι hιc hf hUc
  have hcont : Continuous fun p : G × G => Θ (ι p.1, ι p.2) • f p.2 :=
    (hΘ.1.continuous.comp ((hιc.comp continuous_fst).prodMk (hιc.comp continuous_snd))).smul
      (hf.comp continuous_snd)
  show ContinuousAt (fun g => ∫ z, Θ (ι g, ι z) • f z ∂μ) g₀
  refine continuousAt_of_dominated (bound := Z.indicator fun _ => C) ?_ ?_
    (integrable_indicator_const_of_isCompact μ hZ C) ?_
  · exact Eventually.of_forall fun g =>
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hU] with g hg
    exact Eventually.of_forall fun z => hC g hg z
  · exact Eventually.of_forall fun z =>
      (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Differentiation under the integral sign, for a complete algebra `A`, continuous
multiplicative `ι` and continuous `f`: along a one-parameter subgroup `γ` with
`ι (γ t) = exp (t x)`, the derivative at `0` of
`t ↦ (kernelIntegral Θ f) (g γ(t))` is the smoothing integral of `f` against the kernel
derivative `kernelDerivative x Θ`. -/
theorem hasDerivAt_kernelIntegral [CompleteSpace A] (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ) {f : G → E} (hf : Continuous f)
    (γ : Multiplicative ℝ →* G) (x : A) (hγ : Continuous fun t : ℝ => γ (Multiplicative.ofAdd t))
    (hγx : ∀ t : ℝ, ι (γ (Multiplicative.ofAdd t)) = NormedSpace.exp (t • x)) (g : G) :
    HasDerivAt (fun t : ℝ => kernelIntegral μ ι Θ f (g * γ (Multiplicative.ofAdd t)))
      (kernelIntegral μ ι (kernelDerivative x Θ) f g) 0 := by
  have hΘ' := hΘ.derivative x
  set Γ := (fun t : ℝ => g * γ (Multiplicative.ofAdd t)) '' Icc (-1) 1 with hΓdef
  have hΓ : IsCompact Γ := isCompact_Icc.image (continuous_const.mul hγ)
  obtain ⟨Z, hZ, C, -, hC⟩ := hΘ'.exists_bound hι hιc hf hΓ
  have he : ∀ s : ℝ, ι (g * γ (Multiplicative.ofAdd s)) = ι g * NormedSpace.exp (s • x) :=
    fun s => by rw [hι, hγx]
  have hd : Differentiable ℝ Θ := hΘ.1.differentiable (by simp)
  have hdiff : ∀ (z : G) (t : ℝ), HasDerivAt
      (fun s : ℝ => Θ (ι (g * γ (Multiplicative.ofAdd s)), ι z) • f z)
      (kernelDerivative x Θ (ι (g * γ (Multiplicative.ofAdd t)), ι z) • f z) t := by
    intro z t
    have h1 : HasDerivAt (fun s : ℝ => ι g * NormedSpace.exp (s • x))
        (ι g * (NormedSpace.exp (t • x) * x)) t :=
      (hasDerivAt_exp_smul_const x t).const_mul (ι g)
    have h2 := ((hd (ι g * NormedSpace.exp (t • x), ι z)).hasFDerivAt.comp_hasDerivAt t
      (h1.prodMk (hasDerivAt_const t (ι z)))).smul_const (f z)
    have e : kernelDerivative x Θ (ι g * NormedSpace.exp (t • x), ι z) =
        fderiv ℝ Θ (ι g * NormedSpace.exp (t • x), ι z)
          (ι g * (NormedSpace.exp (t • x) * x), 0) := by
      simp only [kernelDerivative, mul_assoc]
    simp only [he]
    rw [e]
    exact h2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) (z : G) => Θ (ι (g * γ (Multiplicative.ofAdd t)), ι z) • f z)
    (F' := fun (t : ℝ) (z : G) =>
      kernelDerivative x Θ (ι (g * γ (Multiplicative.ofAdd t)), ι z) • f z)
    (bound := Z.indicator fun _ => C) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (hΘ.continuous_apply hιc hf _).aestronglyMeasurable)
    (hΘ.integrable μ hι hιc hf _)
    ((hΘ'.continuous_apply hιc hf _).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => hC _ ⟨t, ht, rfl⟩ z)
    (integrable_indicator_const_of_isCompact μ hZ C)
    (Eventually.of_forall fun z t _ => hdiff z t)
  have h0 : g * γ (Multiplicative.ofAdd (0 : ℝ)) = g := by simp
  simpa only [kernelIntegral, h0] using key.2

/-- **Smoothing integrals of continuous functions are smooth along one-parameter subgroups**
whose image under `ι` is `t ↦ exp (t x)`, for continuous multiplicative `ι` on a locally
compact group and a complete algebra `A`. -/
theorem isSmoothAlong_kernelIntegral [CompleteSpace A] [LocallyCompactSpace G]
    (hι : ∀ g h, ι (g * h) = ι g * ι h) (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ)
    {f : G → E} (hf : Continuous f) {ι' : Type*} (γ : ι' → Multiplicative ℝ →* G)
    (x : ι' → A) (hγ : ∀ i, Continuous fun t : ℝ => γ i (Multiplicative.ofAdd t))
    (hγx : ∀ i (t : ℝ), ι (γ i (Multiplicative.ofAdd t)) = NormedSpace.exp (t • x i)) :
    IsSmoothAlong γ (kernelIntegral μ ι Θ f) :=
  ⟨fun w => kernelIntegral μ ι (kernelWord x w Θ) f, rfl,
    fun w => continuous_kernelIntegral μ hι hιc (hΘ.word x w) hf,
    fun i w h => hasDerivAt_kernelIntegral μ hι hιc (hΘ.word x w) hf (γ i) (x i) (hγ i)
      (hγx i) h⟩

omit [NormedAlgebra ℝ A] [SecondCountableTopology G] [T2Space G] [IsFiniteMeasureOnCompacts μ] in
/-- For a multiplicative map `ι` and a left-invariant measure `μ`, the kernel
`Θ (a, b) = φ (a b)` turns the smoothing integral of `z ↦ F₀ (z⁻¹)` into the left convolution
`g ↦ ∫ φ (ι y) F₀ (y⁻¹ g) dμ(y)`, by the substitution `y = g z`. -/
theorem kernelIntegral_mul [μ.IsMulLeftInvariant] (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (φ : A → ℝ) (F₀ : G → E) (g : G) :
    kernelIntegral μ ι (fun p => φ (p.1 * p.2)) (fun z => F₀ z⁻¹) g =
      ∫ y, φ (ι y) • F₀ (y⁻¹ * g) ∂μ := by
  rw [← integral_mul_left_eq_self (fun y => φ (ι y) • F₀ (y⁻¹ * g)) g]
  unfold kernelIntegral
  congr 1
  funext z
  simp only [hι, mul_inv_rev, inv_mul_cancel_right]

omit [TopologicalSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  [IsFiniteMeasureOnCompacts μ] [IsTopologicalGroup G] in
/-- An average of the differences `F₀ (y⁻¹ g) - F₀ g` against a probability density `κ` is
bounded by a bound of the differences on the support of `κ`, provided the weighted integrand
`y ↦ κ y • F₀ (y⁻¹ g)` is integrable. -/
theorem norm_integral_smul_sub_le [CompleteSpace E] {κ : G → ℝ} (hκ0 : 0 ≤ κ) (hκi : Integrable κ μ)
    (hκ1 : ∫ y, κ y ∂μ = 1) {F₀ : G → E} {g : G}
    (hint : Integrable (fun y => κ y • F₀ (y⁻¹ * g)) μ) {ε : ℝ}
    (hε : ∀ y, κ y ≠ 0 → ‖F₀ (y⁻¹ * g) - F₀ g‖ ≤ ε) :
    ‖(∫ y, κ y • F₀ (y⁻¹ * g) ∂μ) - F₀ g‖ ≤ ε := by
  have h1 : F₀ g = ∫ y, κ y • F₀ g ∂μ := by rw [integral_smul_const, hκ1, one_smul]
  rw [h1, ← integral_sub hint (hκi.smul_const _)]
  calc ‖∫ y, (κ y • F₀ (y⁻¹ * g) - κ y • F₀ g) ∂μ‖ ≤ ∫ y, ε * κ y ∂μ := by
        refine norm_integral_le_of_norm_le (hκi.const_mul ε) (Eventually.of_forall fun y => ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hκ0 y), mul_comm]
        by_cases hy : κ y = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_right (hε y hy) (hκ0 y)
    _ = ε := by rw [integral_const_mul, hκ1, mul_one]

end Kernel

/-! ## Smoothing in the induced picture -/

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The preimage in `G` of a compact set of units of `𝔸` is compact. -/
theorem isCompact_preimage_coe_toUnits {C : Set 𝔸} (hC : IsCompact C)
    (hCu : C ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) :
    IsCompact ((fun g => (R.toUnits g : 𝔸)) ⁻¹' C) := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  have _ := moduleNormedRing_completeSpace 𝔸
  have hU : IsCompact (Units.val ⁻¹' C : Set 𝔸ˣ) :=
    (Units.isOpenEmbedding_val.isEmbedding.isCompact_iff).mpr
      (by rwa [Set.image_preimage_eq_of_subset hCu])
  exact R.isClosedEmbedding.isCompact_preimage hU

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- A product `m exp X n` with `m ∈ M`, `X ∈ 𝔞` and `n ∈ N` lies in the inducing subgroup
`Z_G(A) N`. -/
theorem mul_exp_mul_mem_inducingSubgroup {m : G} (hm : m ∈ P.zeroLeviSubgroup)
    (X : P.splitPart) {n : G} (hn : n ∈ P.nilradicalSubgroup) :
    m * R.exp ⟨X, P.splitPart_le X.2⟩ * n ∈ P.inducingSubgroup := by
  have hX : R.exp ⟨X, P.splitPart_le X.2⟩ ∈ P.leviSubgroup := by
    rw [← coe_splitPartExp]
    exact (P.splitPartExp X).2
  exact P.inducingSubgroup.mul_mem (P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup hm.1) (P.leviSubgroup_le_inducingSubgroup hX))
    (P.nilradicalSubgroup_le_inducingSubgroup hn)

/-- The inducing representation at `(m exp X n)⁻¹` is `e^{-(ν + ρ)(X)} σ(m)⁻¹`. -/
theorem inducingRep_inv_mul_exp_mul {m : G} (hm : m ∈ P.zeroLeviSubgroup) (X : P.splitPart)
    {n : G} (hn : n ∈ P.nilradicalSubgroup) :
    P.inducingRep σ ν ⟨_, P.mul_exp_mul_mem_inducingSubgroup hm X hn⟩⁻¹ =
      Complex.exp (-(ν X + (P.rho X : ℂ))) • σ.action ⟨m, hm⟩⁻¹ := by
  set z : P.leviSubgroup := ⟨m, hm.1⟩ * P.splitPartExp X with hz
  have hzG : (z : G) = m * R.exp ⟨X, P.splitPart_le X.2⟩ := by
    rw [hz, Subgroup.coe_mul, coe_splitPartExp]
  have hL : P.inducingLevi ⟨_, P.mul_exp_mul_mem_inducingSubgroup hm X hn⟩ = z :=
    Subtype.ext (P.inducingLevi_eq z.2 hn (by rw [hzG]))
  have hc : P.splitCoord z = X := P.splitCoord_mul_splitPartExp (m := ⟨m, hm.1⟩) hm X
  have hp : P.zeroLeviPart z = ⟨m, hm⟩ :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem (m := ⟨m, hm.1⟩) hm X)
  rw [inducingRep_apply, map_inv, hL, P.splitCoord_inv, map_inv P.zeroLeviPart, hc, hp]
  simp only [map_neg, Complex.ofReal_neg, neg_add]

/-- A function smooth along the one-parameter subgroups and covariant under `Z_G(A) N` is a
smooth vector of the induced picture. -/
theorem mem_normalizedInductionSmooth_of_covariant {F : G → σ.Space}
    (hs : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F)
    (hcov : ∀ (g : G) (s : P.inducingSubgroup), F (g * s) = P.inducingRep σ ν s⁻¹ (F g)) :
    F ∈ P.normalizedInductionSmooth σ ν := by
  refine ⟨hs, fun g m X n => ?_⟩
  have hm : (m : G) ∈ P.zeroLeviSubgroup := m.2
  have hn : (n : G) ∈ P.nilradicalSubgroup := P.coverN_id.le n.2
  have h := hcov g ⟨_, P.mul_exp_mul_mem_inducingSubgroup hm X hn⟩
  rw [P.inducingRep_inv_mul_exp_mul σ ν hm X hn] at h
  have e : g * (m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * n =
      g * ((m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * n) := by
    simp only [mul_assoc]
  rw [P.coverA_id, e]
  exact h.trans rfl

/-- **Continuous covariant functions lie in the space of the induced representation**: the
class in `L²(K, E)` of a continuous `ψ : K → E` with `ψ(k m) = σ(m)⁻¹ ψ(k)` on `K ∩ M` lies in
the closure of the restrictions to `K` of the smooth vectors. -/
theorem toLp_mem_normalizedInductionSpace {ψ : C(R.maximalCompact, σ.Space)}
    (hψ : P.IsCompactCovariant σ ψ) :
    ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ ∈ P.normalizedInductionSpace σ ν := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ := R.locallyCompactSpace
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  let μ : Measure G := Measure.haar
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  have _ := moduleNormedRing_completeSpace 𝔸
  let ι : G → 𝔸 := fun g => (R.toUnits g : 𝔸)
  have hι : ∀ g h, ι (g * h) = ι g * ι h := fun g h => by simp [ι]
  have hι1 : ι 1 = 1 := by simp [ι]
  have hιc : Continuous ι := Units.continuous_val.comp R.isEmbedding.continuous
  have hιe : IsEmbedding ι := Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  set F₀ := P.compactExtension σ ν ψ with hF₀def
  have hF₀ : Continuous F₀ := continuous_compactExtension hψ ψ.continuous
  rw [normalizedInductionSpace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  intro ε hε
  -- uniform continuity of `F₀` on `K`
  have hK : IsCompact (R.maximalCompact : Set G) := R.isMaximalCompact.1
  have hV : ∀ᶠ y in 𝓝 (1 : G), ∀ k ∈ (R.maximalCompact : Set G),
      ‖F₀ (y⁻¹ * k) - F₀ k‖ < ε / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
    have hc : Continuous fun p : G × G => ‖F₀ (p.1⁻¹ * p.2) - F₀ p.2‖ :=
      ((hF₀.comp (continuous_fst.inv.mul continuous_snd)).sub (hF₀.comp continuous_snd)).norm
    have h0 : ‖F₀ ((1 : G)⁻¹ * k) - F₀ k‖ < ε / 2 := by simpa using half_pos hε
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  rw [hιe.nhds_eq_comap, Filter.eventually_comap, hι1] at hV
  -- a smooth bump at `1 ∈ 𝔸`
  have hs : {b : 𝔸 | ∀ y, ι y = b → ∀ k ∈ (R.maximalCompact : Set G),
      ‖F₀ (y⁻¹ * k) - F₀ k‖ < ε / 2} ∩ Metric.ball 1 (1 / 2) ∈ 𝓝 (1 : 𝔸) :=
    inter_mem hV (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨φ, hφs, hφc, hφd, hφr, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  have hφ0 : ∀ a, 0 ≤ φ a := fun a => (hφr ⟨a, rfl⟩).1
  have hunit : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸) := by
    intro b hb
    have hb' : b ∈ Metric.ball (1 : 𝔸) 1 :=
      Metric.ball_subset_ball (by norm_num) (hφs hb).2
    have hu : IsUnit b := by
      by_contra h
      exact nonunits.subset_compl_ball h hb'
    exact ⟨hu.unit, hu.unit_spec⟩
  have hT : IsCompact (ι ⁻¹' tsupport φ) := R.isCompact_preimage_coe_toUnits hφc hunit
  set κ : G → ℝ := fun y => φ (ι y) with hκdef
  have hκc : Continuous κ := hφd.continuous.comp hιc
  have hκs : HasCompactSupport κ :=
    HasCompactSupport.intro hT fun y hy =>
      show φ (ι y) = 0 from image_eq_zero_of_notMem_tsupport hy
  have hκ0 : 0 ≤ κ := fun y => hφ0 _
  have hκ1 : κ 1 ≠ 0 := by
    show φ (ι 1) ≠ 0
    rw [hι1, hφ1]
    exact one_ne_zero
  have hcpos : 0 < ∫ y, κ y ∂μ :=
    hκc.integral_pos_of_hasCompactSupport_nonneg_nonzero hκs hκ0 hκ1
  set c := ∫ y, κ y ∂μ with hcdef
  -- the smoothing kernel and the smoothed function
  have hΘ : IsSmoothingKernel ι (fun p : 𝔸 × 𝔸 => c⁻¹ * φ (p.1 * p.2)) := by
    refine ⟨contDiff_const.mul (hφd.comp contDiff_mul), tsupport φ, isClosed_tsupport _, hT,
      fun p hp => ?_⟩
    exact subset_tsupport _ (right_ne_zero_of_mul hp)
  set F := kernelIntegral μ ι (fun p : 𝔸 × 𝔸 => c⁻¹ * φ (p.1 * p.2)) (fun z => F₀ z⁻¹)
    with hFdef
  have hFeq : ∀ g, F g = ∫ y, (c⁻¹ * κ y) • F₀ (y⁻¹ * g) ∂μ := fun g =>
    kernelIntegral_mul μ hι (fun a => c⁻¹ * φ a) F₀ g
  have hint : ∀ g, Integrable (fun y => (c⁻¹ * κ y) • F₀ (y⁻¹ * g)) μ := fun g =>
    ((continuous_const.mul hκc).smul (hF₀.comp (continuous_inv.mul continuous_const))
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hT fun y hy => by
        have h0 : φ (ι y) = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [κ, h0])
  have hcov : ∀ (g : G) (s : P.inducingSubgroup),
      F (g * s) = P.inducingRep σ ν s⁻¹ (F g) := by
    intro g s
    rw [hFeq, hFeq, ← (P.inducingRep σ ν s⁻¹).integral_comp_comm (hint g)]
    congr 1
    funext y
    rw [← mul_assoc, hF₀def, compactExtension_mul hψ, ContinuousLinearMap.map_smul_of_tower]
  have hγ : ∀ X : R.lieAlgebra, Continuous fun t : ℝ =>
      R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t) := fun X => by
    simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
    exact R.continuous_exp.comp (continuous_id.smul continuous_const)
  have hγx : ∀ (X : R.lieAlgebra) (t : ℝ),
      ι (R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t)) =
        NormedSpace.exp (t • (X : 𝔸)) := fun X t => by
    simp only [ι, RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply,
      RealReductiveGroup.coe_toUnits_exp]
    rfl
  have hsm : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F :=
    isSmoothAlong_kernelIntegral μ hι hιc hΘ (hF₀.comp continuous_inv) _
      (fun X => (X : 𝔸)) hγ hγx
  have hFmem : F ∈ P.normalizedInductionSmooth σ ν :=
    P.mem_normalizedInductionSmooth_of_covariant σ ν hsm hcov
  refine ⟨P.normalizedInductionRestrict σ ν ⟨F, hFmem⟩, LinearMap.mem_range_self _ _, ?_⟩
  -- the uniform estimate on `K`
  set Fr : C(R.maximalCompact, σ.Space) :=
    P.normalizedInductionCompactRestriction σ ν ⟨F, hFmem⟩ with hFr
  have hsup : ‖ψ - Fr‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
    have hk : ψ k = F₀ k := (compactExtension_apply_compact hψ k).symm
    rw [ContinuousMap.sub_apply, hk, norm_sub_rev]
    change ‖F k - F₀ k‖ ≤ ε / 2
    rw [hFeq]
    refine norm_integral_smul_sub_le μ (κ := fun y => c⁻¹ * κ y)
      (fun y => mul_nonneg (inv_nonneg.mpr hcpos.le) (hκ0 y))
      ((hκc.integrable_of_hasCompactSupport hκs).const_mul _) ?_ (hint k) fun y hy => ?_
    · rw [integral_const_mul, inv_mul_cancel₀ hcpos.ne']
    · have hφy : φ (ι y) ≠ 0 := right_ne_zero_of_mul hy
      exact ((hφs (subset_tsupport _ hφy)).1 y rfl k k.2).le
  have hnorm : ‖(ContinuousMap.toLp 2 R.maximalCompactHaar ℂ :
      C(R.maximalCompact, σ.Space) →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar)‖ ≤ 1 :=
    (ContinuousMap.toLp_norm_le R.maximalCompactHaar).trans (by simp [measureUnivNNReal])
  calc dist (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ ψ)
        (P.normalizedInductionRestrict σ ν ⟨F, hFmem⟩)
      = ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (ψ - Fr)‖ := by
        rw [dist_eq_norm, map_sub]
        rfl
    _ ≤ ‖(ContinuousMap.toLp 2 R.maximalCompactHaar ℂ :
          C(R.maximalCompact, σ.Space) →L[ℂ] Lp σ.Space 2 R.maximalCompactHaar)‖ * ‖ψ - Fr‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (ε / 2) := mul_le_mul hnorm hsup (norm_nonneg _) zero_le_one
    _ < ε := by linarith

end ParabolicPair

end Langlands.RealReductive
