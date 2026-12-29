import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexChart

/-! # An angle chart for the multipliable wall integral -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Archimedean Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.Archimedean.RealBlockFourierFinite
open ComplexKernel (SU restrict)
open _root_.MeasureTheory Set Filter
open scoped ComplexKernel Real _root_.Topology NNReal ENNReal

universe u v b

/-- Jacobian including the coefficient four. -/
def jac (x : ℂ × ℝ) : ℝ≥0 := ⟨4 * (1 + ‖x.1‖ ^ 2) / Real.sin x.2 ^ 2, by positivity⟩

theorem measurable_jac : Measurable jac := by
  unfold jac
  apply Measurable.subtype_mk
  fun_prop

/-- Reference measure with the central change of variables and volume coefficient. -/
def angleMeasure : Measure (ℂ × ℝ) := reference.withDensity (fun x => jac x)

/-- Logarithm of the split coordinate in the chart. -/
def logScale (x : ℂ × ℝ) : ℝ := Real.log (1 + ‖x.1‖ ^ 2) - Real.log (Real.sin x.2)

private theorem jac_exp {x : ℂ × ℝ} (hx : x.2 ∈ Ioo 0 π) :
    ((jac x : ℝ) : ℂ) = 4 * Complex.exp ((Real.log (1 + ‖x.1‖ ^ 2) : ℂ) -
      (Real.log (Real.sin x.2) + Real.log (Real.sin x.2) : ℂ)) := by
  have hs := sin_pos_of_mem_Ioo hx
  have hr : 0 < 1 + ‖x.1‖ ^ 2 := by positivity
  rw [Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Real.exp_log hr, Real.exp_log hs]
  change ((4 * (1 + ‖x.1‖ ^ 2) / Real.sin x.2 ^ 2 : ℝ) : ℂ) = _
  push_cast
  ring

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {w : WeylLift P Q} {r : SU →ₜ* R.maximalCompact} {m : ℤ}
  {H : P.splitPart} {x ν : P.ComplexDual}

private theorem exponent {u : ℂ × ℝ} (hu : u.2 ∈ Ioo 0 π) (ν : P.ComplexDual) (hρ : P.rho H = 2)
    (m : ℤ) :
    ((jac u : ℝ) : ℂ) * Complex.exp (-(ν (logScale u • H) + (P.rho (logScale u • H) : ℂ))) *
      expMode m (u.2 - π / 2) = 4 * weight m (ν H) u := by
  have hs := sin_pos_of_mem_Ioo hu
  have hr : 0 < 1 + ‖u.1‖ ^ 2 := by positivity
  rw [weight, angle, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
    ← Complex.ofReal_log hr.le, ← Complex.ofReal_log hs.le,
    jac_exp hu, map_smul, map_smul, hρ, Complex.real_smul, smul_eq_mul,
    mul_assoc 4, ← Complex.exp_add, ← mul_assoc (Complex.exp _) (Complex.exp _),
    ← Complex.exp_add, mul_assoc]
  unfold logScale
  push_cast
  congr 3
  ring

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

/-- Measured root coordinates with the compact Levi phase on the inducing representation. -/
structure AngleChart (w : WeylLift P Q) [MeasurableSpace w.domain] (μ : Measure w.domain)
    (r : SU →ₜ* R.maximalCompact) (H : P.splitPart)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (m : ℤ) where
  coord : ℂ × ℝ → w.domain
  measurable : Measurable coord
  volume_eq : angleMeasure.map coord = μ
  rho : P.rho H = 2
  factor : ∀ u : ℂ × ℝ, u.2 ∈ Ioo 0 π → ∃ (n : radical Q) (l : R.maximalCompact)
      (a : radical P) (b : P.zeroLeviSubgroup),
    coord u = Quotient.mk _ n ∧ (n : G)⁻¹ * w.rep = ((r (chart u) * l : R.maximalCompact) : G) *
      P.coverA (MonoidHom.id G) (logScale u • H) * (a : G) ∧
    (l : G) = b ∧ ∀ v, σ.action b⁻¹ v = expMode m (u.2 - π / 2) • v

namespace AngleChart

variable (c : AngleChart w μ r H σ m)

theorem height {u : ℂ × ℝ} (hu : u.2 ∈ Ioo 0 π) : w.height (c.coord u) = logScale u • H := by
  obtain ⟨n, l, a, b, hn, he, _, _⟩ := c.factor u hu
  let X := logScale u • H
  have ha : a.val ∈ P.nilradicalSubgroup := by rw [← P.coverN_id]; exact a.property
  let s : P.inducingSubgroup := ⟨P.splitPartExp X * a.val, P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).property)
    (P.nilradicalSubgroup_le_inducingSubgroup ha)⟩
  rw [hn, WeylLift.height_mk, he, P.coverA_id, ← P.coe_splitPartExp, mul_assoc]
  exact (P.iwasawaHeight_eq (k := r (chart u) * l) (s := s) rfl).trans
    (P.splitCoord_inducingLevi_splitPartExp_mul ha s rfl)

theorem weight_eq (ν : P.ComplexDual) {u : ℂ × ℝ} (hu : u.2 ∈ Ioo 0 π) :
    (jac u : ℝ) * w.weight ν (c.coord u) = ‖4 * weight m (ν H) u‖ := by
  have hm : ‖expMode m (u.2 - π / 2)‖ = 1 := by
    simp [expMode, Complex.norm_exp, Complex.mul_re]
  rw [WeylLift.weight, c.height hu, ← exponent hu ν c.rho m, norm_mul, hm, mul_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jac u).coe_nonneg, Complex.norm_exp]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  ring_nf

include c in
theorem initial [BorelSpace w.domain] (hν : 0 < (ν H).re) :
    ν ∈ interior {s | Integrable (w.weight s) μ} := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : ∀ᶠ s : P.ComplexDual in 𝓝 ν, 0 < (s H).re :=
    (Complex.continuous_re.comp (P.wallEval H).continuous).continuousAt.eventually (lt_mem_nhds hν)
  filter_upwards [ho] with s hs
  rw [← c.volume_eq]
  have hm := (w.continuous_weight s).aestronglyMeasurable (μ := angleMeasure.map c.coord)
  rw [integrable_map_measure hm c.measurable.aemeasurable, angleMeasure,
    integrable_withDensity_iff_integrable_coe_smul measurable_jac]
  refine ((integrable_weight m hs).const_mul 4).norm.congr ?_
  filter_upwards [ae_angle] with u hu
  exact (c.weight_eq s hu).symm

set_option maxHeartbeats 800000 in
theorem kernel (k : R.maximalCompact) (F : P.normalizedInductionSmooth σ x) (ν : P.ComplexDual)
    (t : SU) {u : ℂ × ℝ} (hu : u.2 ∈ Ioo 0 π) :
    ((jac u : ℝ) : ℂ) • w.kernel (flatTransport σ x ν F) (k * r t⁻¹ : R.maximalCompact) (c.coord u) =
      (4 * weight m (ν H) u) • F.val ↑(k * r ((chart u)⁻¹ * t)⁻¹) := by
  obtain ⟨n, l, a, b, hn, h, hb, hv⟩ := c.factor u hu
  let j := k * r ((chart u)⁻¹ * t)⁻¹
  have he : (k * r t⁻¹ : R.maximalCompact).val * (n : G)⁻¹ * w.rep =
      (j * l : R.maximalCompact).val * P.coverA (MonoidHom.id G) (logScale u • H) * a.val := by
    dsimp only [j]
    rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, mul_inv_rev, inv_inv,
      map_mul, ← mul_assoc k, mul_assoc (k * _)]
  have hf := (flatTransport σ x ν F).property.2 (j * l : R.maximalCompact).val 1 (logScale u • H) a
  rw [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self, flatTransport_compact,
    Subgroup.coe_mul, hb,
    ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ _ b.property, hv] at hf
  rw [hn, WeylLift.kernel_mk, he, Subgroup.coe_mul, hb, hf, smul_smul, smul_smul,
    exponent hu ν c.rho m]

include c in
set_option maxHeartbeats 800000 in
theorem integral [BorelSpace w.domain] (A : w.Continuation σ μ) (hν : 0 < (ν H).re)
    (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) (F : P.normalizedInductionSmooth σ x)
    (t : SU) : L ((A.value ν (flatTransport σ x ν F)).val (k * r t⁻¹ : R.maximalCompact)) =
      convolution m (ν H) (restrict r x k L F) t := by
  let U := flatTransport σ x ν F
  let j := k * r t⁻¹
  obtain ⟨hi, he⟩ := A.realizes_value (c.initial hν) U j
  rw [← he, ← L.integral_comp_comm hi, convolution_apply m hν, ← integral_const_mul]
  conv_lhs => rw [← c.volume_eq]
  have hm : Continuous (fun x => L (w.kernel U j x)) :=
    L.continuous.comp (w.continuous_kernel U j)
  rw [integral_map c.measurable.aemeasurable hm.aestronglyMeasurable,
    angleMeasure, integral_withDensity_eq_integral_smul measurable_jac]
  apply integral_congr_ae
  filter_upwards [ae_angle] with u hu
  dsimp only [U,j]
  rw [NNReal.smul_def, Complex.real_smul, ← smul_eq_mul, ← map_smul, c.kernel k F ν t hu,
    map_smul, smul_eq_mul, mul_assoc]
  rfl

end AngleChart
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
