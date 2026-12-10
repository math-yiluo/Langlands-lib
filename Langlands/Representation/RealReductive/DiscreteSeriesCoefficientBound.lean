import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement
import Langlands.Representation.RealReductive.NormalizedInverseCoefficient
import Langlands.Representation.RealReductive.OrbitalIntegral

/-!
# Pointwise bounds for normalized inverse coefficients of discrete series

From the decay statement `DiscreteSeriesCoefficientDecayStatement` (S6.7) we derive, for a
normalized inverse coefficient `b(g) = d ⟪x, π(g⁻¹) x⟫` of an irreducible discrete series
representation, the bound `‖b g‖ ≤ C Ξ(g) (1 + σ(g))^{-r}` on `⁰G` for every `r ≥ 0`.
-/

noncomputable section

open MeasureTheory ComplexConjugate
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open Langlands.TraceFormula (twistedOrbitFunction)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- If the split component acts on `π` through the scalars `(χ a)⁻¹`, and `π` has a unit
vector, then the character `χ⁻¹` is continuous: its values are the coefficients
`⟪x, π(a) x⟫` of a unit vector, and those of its inverse `χ` are `⟪x, π(a⁻¹) x⟫`. -/
theorem continuous_inv_of_action_eq_smul (π : HilbertRepresentation.{v, w} G)
    (χ : R.splitComponent →* ℂˣ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} (hx : ‖x‖ = 1) :
    Continuous (χ⁻¹ : R.splitComponent →* ℂˣ) := by
  have hcoef : ∀ a : R.splitComponent, ⟪x, π.action (a : G) x⟫_ℂ = (↑((χ a)⁻¹) : ℂ) := by
    intro a
    rw [hχ, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp
  have hcont : Continuous fun a : R.splitComponent => ⟪x, π.action (a : G) x⟫_ℂ :=
    continuous_const.inner
      (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have : (Units.val ∘ (χ⁻¹ : R.splitComponent →* ℂˣ)) =
        fun a : R.splitComponent => ⟪x, π.action (a : G) x⟫_ℂ := by
      funext a
      simp [hcoef]
    rw [this]
    exact hcont
  · have : (fun a : R.splitComponent => (↑((χ⁻¹ : R.splitComponent →* ℂˣ) a)⁻¹ : ℂ)) =
        fun a : R.splitComponent => ⟪x, π.action ((a⁻¹ : R.splitComponent) : G) x⟫_ℂ := by
      funext a
      rw [hcoef]
      simp
    rw [this]
    exact hcont.comp continuous_inv

/-- For a representation unitary on `⁰G`, the inverse coefficient `⟪x, π(g⁻¹) x⟫` has the
norm of the coefficient `⟪x, π(g) x⟫`. -/
theorem norm_inner_action_inv_eq {π : HilbertRepresentation.{v, w} G}
    (hU : IsUnitaryOnZeroGroup R π) (x : π.Space) (g : R.zeroGroup) :
    ‖⟪x, π.action (g : G)⁻¹ x⟫_ℂ‖ = ‖⟪x, π.action (g : G) x⟫_ℂ‖ := by
  have hx' : π.action (g : G) (π.action (g : G)⁻¹ x) = x := by
    have := congrArg (fun T : π.Space →L[ℂ] π.Space => T x) (map_mul π.action (g : G) (g : G)⁻¹)
    simpa using this.symm
  have h := hU g x (π.action (g : G)⁻¹ x)
  rw [hx'] at h
  rw [← h, norm_inner_symm]

/-! ## Orbit functions dominated by a weight -/

section Domination

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The orbit function `ẋ ↦ f(x⁻¹ γ x)` of a continuous function is continuous on the coset
space of the centralizer, which carries the quotient topology. -/
theorem continuous_twistedOrbitFunction_id (γ : H) {A : Type*} [TopologicalSpace A]
    {f : H → A} (hf : Continuous f) :
    Continuous (twistedOrbitFunction (MonoidHom.id H) γ f) :=
  continuous_quot_lift _ (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id))

/-- If a continuous `f` is bounded by `C w` and the orbit function of `w` at `γ` is integrable
on the coset space, then so is the orbit function of `f`. -/
theorem integrable_twistedOrbitFunction_of_norm_le {γ : H}
    [MeasurableSpace (Langlands.QuotientIntegration.LeftQuotient
      (Langlands.TraceFormula.twistedCentralizer (MonoidHom.id H) γ))]
    [OpensMeasurableSpace (Langlands.QuotientIntegration.LeftQuotient
      (Langlands.TraceFormula.twistedCentralizer (MonoidHom.id H) γ))]
    {ν : Measure (Langlands.QuotientIntegration.LeftQuotient
      (Langlands.TraceFormula.twistedCentralizer (MonoidHom.id H) γ))}
    {f : H → ℂ} {w : H → ℝ} {C : ℝ} (hf : Continuous f) (hfw : ∀ g, ‖f g‖ ≤ C * w g)
    (hw : Integrable (twistedOrbitFunction (MonoidHom.id H) γ w) ν) :
    Integrable (twistedOrbitFunction (MonoidHom.id H) γ f) ν := by
  refine (hw.const_mul C).mono' (continuous_twistedOrbitFunction_id γ hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h x => exact hfw _

/-- If a continuous `f` is bounded by `C w` and `x ↦ w(x⁻¹ y x)` is integrable, then so is
`x ↦ f(x⁻¹ y x)`, with the integral of its norm at most `C ∫ w(x⁻¹ y x) dx`. -/
theorem integrable_conj_of_norm_le [MeasurableSpace H] [OpensMeasurableSpace H]
    {ν : Measure H} {f : H → ℂ} {w : H → ℝ} {C : ℝ} (hf : Continuous f)
    (hfw : ∀ g, ‖f g‖ ≤ C * w g) {y : H} (hw : Integrable (fun x => w (x⁻¹ * y * x)) ν) :
    Integrable (fun x => f (x⁻¹ * y * x)) ν ∧
      ∫ x, ‖f (x⁻¹ * y * x)‖ ∂ν ≤ C * ∫ x, w (x⁻¹ * y * x) ∂ν := by
  have hmeas : AEStronglyMeasurable (fun x => f (x⁻¹ * y * x)) ν :=
    (hf.comp (by fun_prop)).aestronglyMeasurable
  refine ⟨(hw.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun x => hfw _), ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
    (hw.const_mul C) (Filter.Eventually.of_forall fun x => hfw _)

end Domination

/-- A normalized inverse coefficient is continuous on `⁰G`. -/
theorem continuous_normalizedInverseCoefficient (π : HilbertRepresentation.{v, w} G)
    (x : π.Space) (d : ℝ) : Continuous (R.normalizedInverseCoefficient π x d) := by
  have h : R.normalizedInverseCoefficient π x d =
      fun g : R.zeroGroup => (d : ℂ) * ⟪x, π.action ((g⁻¹ : R.zeroGroup) : G) x⟫_ℂ := by
    funext g
    simp [RealReductiveGroup.normalizedInverseCoefficient]
  rw [h]
  exact continuous_const.mul ((continuous_coefficient R π x x).comp continuous_inv)

/-- For `π` unitary on `⁰G`, the normalized inverse coefficient satisfies
`b(g⁻¹) = conj (b g)`. -/
theorem normalizedInverseCoefficient_inv {π : HilbertRepresentation.{v, w} G}
    (hU : IsUnitaryOnZeroGroup R π) (x : π.Space) (d : ℝ) (g : R.zeroGroup) :
    R.normalizedInverseCoefficient π x d g⁻¹ = conj (R.normalizedInverseCoefficient π x d g) := by
  have hx' : π.action (g : G) (π.action (g : G)⁻¹ x) = x := by
    have := congrArg (fun T : π.Space →L[ℂ] π.Space => T x) (map_mul π.action (g : G) (g : G)⁻¹)
    simpa using this.symm
  have h := hU g (π.action (g : G)⁻¹ x) x
  rw [hx'] at h
  simp only [RealReductiveGroup.normalizedInverseCoefficient, Subgroup.coe_inv, inv_inv, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  rw [h]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- **Pointwise bound of a normalized inverse coefficient**, from the decay statement S6.7:
for every Iwasawa coordinate system and every `r ≥ 0` there is `C ≥ 0` with
`‖b g‖ ≤ C Ξ(g) (1 + σ(g))^{-r}` on `⁰G`. -/
theorem norm_normalizedInverseCoefficient_le
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R) (hR : R.IsInnerType)
    (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : R.zeroGroup,
      ‖R.normalizedInverseCoefficient π x d g‖ ≤
        C * (RealReductiveGroup.sphericalXi dI (g : G) *
          (1 + R.cartanLength (g : G)) ^ (-r)) := by
  obtain ⟨hxK, hx1, hd, -⟩ := hx
  have hν := hdecay hR dI μ hμ π χ⁻¹ hπ hDS (continuous_inv_of_action_eq_smul π χ hχ hx1)
    (fun a y => by rw [hχ, MonoidHom.inv_apply]) x hxK x hxK r hr
  refine ⟨d * (HarishChandraSchwartz.nu
      (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi dI (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) r
      (fun g : R.zeroGroup => ⟪x, π.action (g : G) x⟫_ℂ)).toReal,
    mul_nonneg hd.le ENNReal.toReal_nonneg, fun g => ?_⟩
  have hle := HarishChandraSchwartz.norm_le_of_nu
    (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi_pos dI (g : G))
    (fun g : R.zeroGroup => R.cartanLength_nonneg (g : G)) hν.ne g
  rw [RealReductiveGroup.normalizedInverseCoefficient, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hd.le, norm_inner_action_inv_eq hDS.1, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hd.le

/-- The order-zero seminorms of a normalized inverse coefficient are finite, by S6.7. -/
theorem nu_normalizedInverseCoefficient_lt_top
    (hdecay : DiscreteSeriesCoefficientDecayStatement.{u, v, w} R) (hR : R.IsInnerType)
    (dI : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hπ : π.IsIrreducible) (hDS : IsDiscreteSeries R π μ)
    (hχ : ∀ (a : R.splitComponent) (y : π.Space), π.action (a : G) y = (↑((χ a)⁻¹) : ℂ) • y)
    {x : π.Space} {d : ℝ} (hx : R.IsNormalizedInverseCoefficient π μ x d)
    (s : ℝ) (hs : 0 ≤ s) :
    HarishChandraSchwartz.nu
      (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi dI (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) s
      (R.normalizedInverseCoefficient π x d) < ⊤ := by
  obtain ⟨hxK, hx1, hd, -⟩ := hx
  have hν := hdecay hR dI μ hμ π χ⁻¹ hπ hDS (continuous_inv_of_action_eq_smul π χ hχ hx1)
    (fun a y => by rw [hχ, MonoidHom.inv_apply]) x hxK x hxK s hs
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := d)) hν)
  unfold HarishChandraSchwartz.nu
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun g => ?_
  rw [← mul_assoc]
  apply le_of_eq
  congr 1
  show ‖(d : ℂ) * ⟪x, π.action (g : G)⁻¹ x⟫_ℂ‖ₑ =
    ENNReal.ofReal d * ‖⟪x, π.action (g : G) x⟫_ℂ‖ₑ
  rw [enorm_mul]
  congr 1
  · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hd.le]
  · rw [← ofReal_norm, ← ofReal_norm, norm_inner_action_inv_eq hDS.1]

end Langlands.RealReductive
