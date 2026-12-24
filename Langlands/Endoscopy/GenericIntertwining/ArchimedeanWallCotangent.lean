import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealRotation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallLineTests
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The unnormalized Weyl integral in a real cotangent chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel

open Langlands.RealReductive Langlands.Archimedean Langlands.Archimedean.RealSwapLandingRankOne
open _root_.MeasureTheory Set Filter
open scoped Real _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  {x ν : P.ComplexDual} {e : Fin 2} {r : Rotation R}

/-- The half turn belongs to the inducing group and its inverse acts by the specified sign. -/
def Rotation.HalfTurn (r : Rotation R) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (e : Fin 2) : Prop :=
  ∃ m : P.zeroLeviSubgroup, (r.rot π : G) = m ∧
    ∀ v, σ.action m⁻¹ v = (-1 : ℂ) ^ e.val • v

theorem Rotation.HalfTurn.parity (h : r.HalfTurn σ e) (k : R.maximalCompact)
    (L : StrongDual ℂ σ.Space) (F : P.normalizedInductionSmooth σ x) (t : ℝ) :
    r.test x k L (t + π) F = (-1 : ℂ) ^ e.val * r.test x k L t F := by
  obtain ⟨m, hm, he⟩ := h
  change L (F.val ↑(k * r.rot (t + π))) = _ * L (F.val ↑(k * r.rot t))
  rw [r.add, ← mul_assoc, Subgroup.coe_mul, hm,
    ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ _ m.property,
    he, map_smul, smul_eq_mul]

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

/-- A measured real coordinate and the Iwasawa factorization of its inverse representatives. -/
structure CotangentChart (w : WeylLift P Q) [MeasurableSpace w.domain] (μ : Measure w.domain)
    (r : Rotation R) (H : P.splitPart) where
  coord : ℝ → w.domain
  measurable : Measurable coord
  volume_eq : Measure.map coord volume = μ
  rho : P.rho H = 1
  factor : ∀ θ ∈ Ioo 0 π, ∃ (n : radical Q) (m : radical P),
    coord (cotan θ) = Quotient.mk _ n ∧
    (n : G)⁻¹ * w.rep = (r.rot (θ - π / 2) : G) *
      P.coverA (MonoidHom.id G) (-Real.log (Real.sin θ) • H) * (m : G)

namespace CotangentChart

variable (c : CotangentChart w μ r H)

theorem height {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    w.height (c.coord (cotan θ)) = -Real.log (Real.sin θ) • H := by
  obtain ⟨n, m, hn, h⟩ := c.factor θ hθ
  let X := -Real.log (Real.sin θ) • H
  have hm : m.val ∈ P.nilradicalSubgroup := by rw [← P.coverN_id]; exact m.property
  let s : P.inducingSubgroup := ⟨P.splitPartExp X * m.val, P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).property)
    (P.nilradicalSubgroup_le_inducingSubgroup hm)⟩
  rw [hn, WeylLift.height_mk, h, P.coverA_id, ← P.coe_splitPartExp, mul_assoc]
  exact (P.iwasawaHeight_eq (k := r.rot (θ - π / 2)) (s := s) rfl).trans
    (P.splitCoord_inducingLevi_splitPartExp_mul hm s rfl)

theorem weight_le (hν : 1 ≤ (ν H).re) (a : ℝ) : w.weight ν (c.coord a) ≤ (1 + a ^ 2)⁻¹ := by
  obtain ⟨θ, hθ, rfl⟩ := show a ∈ cotan '' Ioo 0 π by rw [cotan_image]; trivial
  have hs := sin_pos_of_mem_Ioo hθ
  have hl := Real.log_nonpos hs.le (Real.sin_le_one θ)
  have he : (1 + cotan θ ^ 2)⁻¹ = Real.sin θ ^ 2 := by
    unfold cotan
    rw [div_pow, inv_eq_iff_eq_inv]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [he, WeylLift.weight, c.height hθ, map_smul, map_smul, c.rho,
    Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul, mul_one]
  calc
    _ ≤ Real.exp (Real.log (Real.sin θ) + Real.log (Real.sin θ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = _ := by rw [Real.exp_add, Real.exp_log hs, sq]

include c in
theorem initial [BorelSpace w.domain] (hν : 1 < (ν H).re) :
    ν ∈ interior {s | Integrable (w.weight s) μ} := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : ∀ᶠ s : P.ComplexDual in 𝓝 ν, 1 < (s H).re :=
    ((Complex.continuous_re.comp (P.wallEval H).continuous).continuousAt.eventually
      (lt_mem_nhds hν))
  filter_upwards [ho] with s hs
  rw [← c.volume_eq]
  have hm := (w.continuous_weight s).aestronglyMeasurable (μ := volume.map c.coord)
  rw [integrable_map_measure hm c.measurable.aemeasurable]
  refine integrable_inv_one_add_sq.mono' ((w.continuous_weight s).stronglyMeasurable.comp_measurable
    c.measurable).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (show 0 ≤ w.weight s (c.coord a) from (Real.exp_pos _).le)]
  exact c.weight_le hs.le a

private theorem exponent {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (ν : P.ComplexDual) (hρ : P.rho H = 1) :
    Complex.exp (-(ν (-Real.log (Real.sin θ) • H) + (P.rho (-Real.log (Real.sin θ) • H) : ℂ))) =
      (Real.sin θ : ℂ) ^ (ν H + 1) := by
  have hs := sin_pos_of_mem_Ioo hθ
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
    ← Complex.ofReal_log hs.le, map_smul, map_smul, hρ, Complex.real_smul, smul_eq_mul, mul_one]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem kernel (k : R.maximalCompact) (F : P.normalizedInductionSmooth σ x) (ν : P.ComplexDual)
    (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    w.kernel (flatTransport σ x ν F) (k * r.rot t : R.maximalCompact) (c.coord (cotan θ)) =
      (Real.sin θ : ℂ) ^ (ν H + 1) • F.val ↑(k * r.rot (θ + (t - π / 2))) := by
  obtain ⟨n, m, hn, h⟩ := c.factor θ hθ
  let l := k * r.rot (θ + (t - π / 2))
  have he : (k * r.rot t : R.maximalCompact).val * (n : G)⁻¹ * w.rep =
      l.val * P.coverA (MonoidHom.id G) (-Real.log (Real.sin θ) • H) * m.val := by
    rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, mul_assoc k, ← r.add,
      show t + (θ - π / 2) = θ + (t - π / 2) by ring]
  have hf := (flatTransport σ x ν F).property.2 l.val 1 (-Real.log (Real.sin θ) • H) m
  rw [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self,
    exponent hθ ν c.rho, flatTransport_compact] at hf
  rw [hn, WeylLift.kernel_mk, he]
  exact hf

include c in
set_option maxHeartbeats 800000 in
theorem integral [BorelSpace w.domain] (A : w.Continuation σ μ) (hν : 1 < (ν H).re)
    (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) (F : P.normalizedInductionSmooth σ x)
    (t : ℝ) : ∃ f : ℝ → ℂ,
      L ((A.value ν (flatTransport σ x ν F)).val (k * r.rot t : R.maximalCompact)) = (∫ a, f a) ∧
      ∀ θ ∈ Ioo 0 π, f (cotan θ) = (Real.sin θ : ℂ) ^ (ν H + 1) *
        r.test x k L (θ + (t - π / 2)) F := by
  let U := flatTransport σ x ν F
  let j := k * r.rot t
  obtain ⟨hi, he⟩ := A.realizes_value (c.initial hν) U j
  refine ⟨fun a => L (w.kernel U j (c.coord a)), ?_, ?_⟩
  · rw [← he, ← L.integral_comp_comm hi]
    conv_lhs => rw [← c.volume_eq]
    exact integral_map c.measurable.aemeasurable
      ((L.continuous.comp (w.continuous_kernel U j)).aestronglyMeasurable)
  · intro θ hθ
    dsimp only [U, j]
    rw [c.kernel k F ν t hθ, map_smul, smul_eq_mul]
    rfl

end CotangentChart
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel
