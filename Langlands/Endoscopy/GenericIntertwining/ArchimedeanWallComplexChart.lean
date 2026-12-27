import Langlands.LocalFactor.Archimedean.ComplexTateZeta
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexOrbit

/-! # The measured complex chart in the compact picture -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Langlands.RealReductive Langlands.Archimedean Langlands.Archimedean.ComplexUnitary
open _root_.MeasureTheory Filter
open scoped _root_.Topology ENNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {w : WeylLift P Q} {r : SU →ₜ* R.maximalCompact} {m : ℤ}
  {H : P.splitPart} {x ν : P.ComplexDual}

/-- Restriction along the inverse compact argument makes right multiplication on the group
correspond to left multiplication on the test domain. -/
def restrict (r : SU →ₜ* R.maximalCompact) (x : P.ComplexDual) (k : R.maximalCompact)
    (L : StrongDual ℂ σ.Space) : P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ) where
  toFun F := ⟨fun t => L (F.val (k * r t⁻¹ : R.maximalCompact)),
    L.continuous.comp ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property).comp
      (continuous_subtype_val.comp (continuous_const.mul (r.continuous.comp continuous_inv))))⟩
  map_add' _ _ := ContinuousMap.ext fun _ => map_add L _ _
  map_smul' c _ := ContinuousMap.ext fun _ => map_smul L c _

theorem separate (r : SU →ₜ* R.maximalCompact) (F V : P.normalizedInductionSmooth σ x)
    (h : ∀ k L, restrict r x k L F 1 = restrict r x k L V 1) : F = V := by
  apply ext_compact σ x
  intro k
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L => ?_
  simpa [restrict] using h k L

/-- The diagonal circle lies in the inducing group and acts with the indicated weight. -/
def CircleAction (r : SU →ₜ* R.maximalCompact)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (m : ℤ) : Prop :=
  ∀ t : ℝ, ∃ u : P.zeroLeviSubgroup, (r (circle t) : G) = u ∧
    ∀ v, σ.action u v = Complex.exp (m * (t * Complex.I)) • v

theorem CircleAction.act (h : CircleAction r σ m) (hw : w.rep = 1) :
    CircleAction r (w.act σ) m := by
  intro t
  obtain ⟨a, ha, he⟩ := h t
  refine ⟨w.levi.symm a, ha.trans ?_, fun v => ?_⟩
  · simpa [hw] using w.conjM (w.levi.symm a)
  · change σ.action (w.levi (w.levi.symm a)) v = _
    rw [w.levi.apply_symm_apply, he]

theorem CircleAction.weight (h : CircleAction r σ m) (k : R.maximalCompact)
    (L : StrongDual ℂ σ.Space) (F : P.normalizedInductionSmooth σ x) :
    Weight m (restrict r x k L F) := by
  intro t s
  obtain ⟨u, hu, he⟩ := h t
  change L (F.val ↑(k * r (circle t * s)⁻¹)) = _ * L (F.val ↑(k * r s⁻¹))
  rw [mul_inv_rev, map_mul, ← mul_assoc, Subgroup.coe_mul, map_inv r (circle t),
    Subgroup.coe_inv, hu]
  change L (F.val (↑(k * r s⁻¹) * (↑(u⁻¹) : G))) = _
  rw [ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ _ (u⁻¹).property,
    inv_inv, he, map_smul, smul_eq_mul]

def logRadius (z : ℂ) : ℝ := Real.log (chartNormSq z) / 2

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

/-- Quotient measure and Iwasawa data in one complex root direction. -/
structure PlanarChart (w : WeylLift P Q) [MeasurableSpace w.domain] (μ : Measure w.domain)
    (r : SU →ₜ* R.maximalCompact) (H : P.splitPart) where
  coord : ℂ → w.domain
  measurable : Measurable coord
  volume_eq : LocalFactor.ComplexTate.measure.map coord = μ
  rho : P.rho H = 2
  factor : ∀ z, ∃ (n : radical Q) (a : radical P),
    coord z = Quotient.mk _ n ∧ (n : G)⁻¹ * w.rep = (r (chart z) : G) *
      P.coverA (MonoidHom.id G) (logRadius z • H) * (a : G)

namespace PlanarChart

variable (c : PlanarChart w μ r H)

theorem height (z : ℂ) : w.height (c.coord z) = logRadius z • H := by
  obtain ⟨n, a, hn, he⟩ := c.factor z
  let X := logRadius z • H
  have ha : a.val ∈ P.nilradicalSubgroup := by rw [← P.coverN_id]; exact a.property
  let s : P.inducingSubgroup := ⟨P.splitPartExp X * a.val, P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).property)
    (P.nilradicalSubgroup_le_inducingSubgroup ha)⟩
  rw [hn, WeylLift.height_mk, he, P.coverA_id, ← P.coe_splitPartExp, mul_assoc]
  exact (P.iwasawaHeight_eq (k := r (chart z)) (s := s) rfl).trans
    (P.splitCoord_inducingLevi_splitPartExp_mul ha s rfl)

private theorem exponent (ν : P.ComplexDual) (z : ℂ) (hρ : P.rho H = 2) :
    Complex.exp (-(ν (logRadius z • H) + (P.rho (logRadius z • H) : ℂ))) =
      swapRadial (ν H / 2) z := by
  rw [swapRadial, map_smul, map_smul, hρ, Complex.real_smul, smul_eq_mul, logRadius]
  push_cast
  congr 1
  ring

theorem weight_eq (ν : P.ComplexDual) (z : ℂ) :
    w.weight ν (c.coord z) = ‖swapRadial (ν H / 2) z‖ := by
  rw [WeylLift.weight, c.height, ← exponent ν z c.rho, Complex.norm_exp]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  congr 1
  ring

include c in
theorem initial [BorelSpace w.domain] (hν : 0 < (ν H / 2).re) :
    ν ∈ interior {s | Integrable (w.weight s) μ} := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : ∀ᶠ s : P.ComplexDual in 𝓝 ν, 0 < (s H / 2).re :=
    ((Complex.continuous_re.comp ((P.wallEval H).continuous.div_const 2)).continuousAt.eventually
      (lt_mem_nhds hν))
  filter_upwards [ho] with s hs
  rw [← c.volume_eq]
  have hm := (w.continuous_weight s).aestronglyMeasurable
    (μ := LocalFactor.ComplexTate.measure.map c.coord)
  rw [integrable_map_measure hm c.measurable.aemeasurable]
  have hi : Integrable (swapRadial (s H / 2)) := by simpa using integrable_radial 0 0 0 0 hs
  simp only [Function.comp_def, c.weight_eq, LocalFactor.ComplexTate.measure]
  exact hi.norm.smul_measure (by norm_num)

set_option maxHeartbeats 600000 in
theorem kernel (k : R.maximalCompact) (F : P.normalizedInductionSmooth σ x) (ν : P.ComplexDual)
    (t : SU) (z : ℂ) :
    w.kernel (flatTransport σ x ν F) (k * r t⁻¹ : R.maximalCompact) (c.coord z) =
      swapRadial (ν H / 2) z • F.val ↑(k * r ((chart z)⁻¹ * t)⁻¹) := by
  obtain ⟨n, a, hn, h⟩ := c.factor z
  let l := k * r ((chart z)⁻¹ * t)⁻¹
  have he : (k * r t⁻¹ : R.maximalCompact).val * (n : G)⁻¹ * w.rep =
      l.val * P.coverA (MonoidHom.id G) (logRadius z • H) * a.val := by
    dsimp only [l]
    rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, mul_inv_rev, inv_inv,
      map_mul, mul_assoc k]
  have hf := (flatTransport σ x ν F).property.2 l.val 1 (logRadius z • H) a
  rw [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self,
    exponent ν z c.rho, flatTransport_compact] at hf
  rw [hn, WeylLift.kernel_mk, he]
  exact hf

include c in
set_option maxHeartbeats 800000 in
theorem integral [BorelSpace w.domain] (A : w.Continuation σ μ) (hν : 0 < (ν H / 2).re)
    (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) (F : P.normalizedInductionSmooth σ x)
    (t : SU) : L ((A.value ν (flatTransport σ x ν F)).val (k * r t⁻¹ : R.maximalCompact)) =
      convolution (ν H / 2) (restrict r x k L F) t := by
  let U := flatTransport σ x ν F
  let j := k * r t⁻¹
  obtain ⟨hi, he⟩ := A.realizes_value (c.initial hν) U j
  rw [← he, ← L.integral_comp_comm hi, convolution_apply hν]
  conv_lhs => rw [← c.volume_eq]
  have hm : Continuous (fun x => L (w.kernel U j x)) :=
    L.continuous.comp (w.continuous_kernel U j)
  rw [integral_map c.measurable.aemeasurable hm.aestronglyMeasurable,
    LocalFactor.ComplexTate.measure, integral_smul_measure]
  dsimp only [U,j]
  simp_rw [c.kernel k F ν t, map_smul, smul_eq_mul]
  norm_num [Complex.real_smul, restrict, mul_inv_rev]

end PlanarChart
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
