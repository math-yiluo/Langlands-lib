import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSL2
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallJacobian
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementTopology
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The two half-sums from a measured split root coordinate -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart} {T : ParabolicPair L.zeroLevi}

/-- The difference of the two half-sums determines each one along a wall line. -/
theorem Refines.rho_of_difference (a : Refines Q L T) (a' : Refines P L T.oppositePair)
    (hw : w.rep = 1) (hH : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸))
    {d : ℝ} (hd : 0 < d) (he : Q.rho (w.split.symm H) - P.rho H = -(2 * d)) :
    P.rho H = d ∧ Q.rho (-w.split.symm H) = d := by
  obtain ⟨⟨X, Y⟩, hXY⟩ := a.sumEquiv.surjective (w.split.symm H)
  have hx := a.rho_difference a' hw X Y
  rw [hXY, w.split.apply_symm_apply] at hx
  have hr : T.rho X = -d := by linarith
  obtain ⟨r, hxr⟩ := Submodule.mem_span_singleton.mp (hH X)
  have hm : r • H = a'.splitIn X := Subtype.ext (hxr.trans (a'.coe_splitIn X).symm)
  have hp : r * P.rho H = d := by
    rw [← smul_eq_mul, ← map_smul, hm, a'.rho_splitIn, T.rho_oppositePair, hr, neg_neg]
  have hq : r * Q.rho (w.split.symm H) = -d := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, hm, ← a.split_transport a' hw,
      w.split.symm_apply_apply, a.rho_splitIn, hr]
  have hn : r ≠ 0 := left_ne_zero_of_mul (hp.trans_ne hd.ne')
  have hs : P.rho H + Q.rho (w.split.symm H) = 0 := by
    apply (mul_eq_zero.mp (show r * (P.rho H + Q.rho (w.split.symm H)) = 0 by
      rw [mul_add, hp, hq, add_neg_cancel])).resolve_left hn
  rw [map_neg]
  constructor <;> linarith

namespace RootMap

variable {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} (h : RootMap w H ι)

theorem dilate (x : F) :
    P.coverA (MonoidHom.id G) H * (h.upperRoot (-x) : G) * (P.coverA (MonoidHom.id G) H)⁻¹ =
      (h.upperRoot (-(Real.exp 2 • x)) : G) := by
  have ha := h.cover 1
  rw [one_smul] at ha
  have he : ((splitScale F 1 : F) ^ 2 * (-x)) = -(Real.exp 2 • x) := by
    change (↑(Real.exp 1) : F) ^ 2 * (-x) = _
    rw [RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_pow, sq, ← Real.exp_add,
      one_add_one_eq_two, mul_neg]
  change _ * ι (sl2Upper (-x)) * _ = ι (sl2Upper _)
  rw [← ha, ← map_mul, SL2.root_action, map_mul, mul_inv_cancel_right, he]

/-- The same additive measure on the root field gives the two quotient measures. -/
structure Measured [MeasurableSpace F] (ν : Measure F) [MeasurableSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] (μ : Measure w.domain)
    (η : Measure w.inverseLift.domain) : Prop where
  source_eq : ν.map h.forward = μ
  target_eq : ν.map h.backward = η

variable [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [IsAddHaarMeasure ν]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  {η : Measure w.inverseLift.domain} [IsFiniteMeasureOnCompacts η]

set_option maxHeartbeats 800000 in
theorem difference (hm : ν.map h.backward = η) (hη : w.inverseLift.MeasureLaw η) :
    Q.rho (w.split.symm H) - P.rho H = -(2 * (Module.finrank ℝ F : ℝ)) := by
  obtain ⟨φ, hφ, hc, he⟩ := hη.conj 1 H
  have hd : φ ∘ h.backward = h.backward ∘ (Real.exp 2 • ·) := by
    funext x
    obtain ⟨y, hy, hy'⟩ := hc (h.upperRoot (-x))
    have : y = h.upperRoot (-(Real.exp 2 • x)) := by
      apply Subtype.ext
      rw [hy, Subgroup.coe_one, one_mul, h.dilate]
    exact hy'.trans (congrArg (Quotient.mk _) this)
  have hf := h.continuous_backward.measurable
  have hs : η.map φ = ENNReal.ofReal (Real.exp (-(2 * (Module.finrank ℝ F : ℝ)))) • η := by
    rw [← hm, Measure.map_map hφ hf, hd,
      ← Measure.map_map hf (show Measurable (fun x : F => Real.exp 2 • x) by fun_prop),
      map_addHaar_smul ν (Real.exp_pos 2).ne', Measure.map_smul _ hf.aemeasurable,
      ← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), mul_comm _ (2 : ℝ)]
  let K := h.backward '' Metric.closedBall 0 1
  have := w.inverseLift.hausdorff_domain
  have hk : IsCompact K := (isCompact_closedBall _ _).image h.continuous_backward
  have hk₀ : η K ≠ 0 := by
    rw [← hm, Measure.map_apply hf hk.measurableSet]
    exact (lt_of_lt_of_le (Metric.measure_ball_pos ν (0 : F) one_pos)
      (measure_mono (Metric.ball_subset_closedBall.trans (subset_preimage_image _ _)))).ne'
  have hm' := congrArg (fun m : Measure w.inverseLift.domain => m K) (he.symm.trans hs)
  simp only [Measure.smul_apply, smul_eq_mul] at hm'
  have hreal := congrArg ENNReal.toReal ((ENNReal.mul_left_inj hk₀ hk.measure_lt_top.ne).mp hm')
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  exact Real.exp_injective hreal

theorem rho (a : Refines Q L T) (a' : Refines P L T.oppositePair)
    (hH : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸))
    (hm : ν.map h.backward = η) (hη : w.inverseLift.MeasureLaw η) :
    P.rho H = Module.finrank ℝ F ∧ Q.rho (-w.split.symm H) = Module.finrank ℝ F :=
  a.rho_of_difference a' h.rep hH (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := F)))
    (h.difference hm hη)

end RootMap
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
