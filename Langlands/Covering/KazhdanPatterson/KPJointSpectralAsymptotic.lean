import Langlands.Covering.KazhdanPatterson.KPJointSpectralCorrection
import Langlands.Covering.KazhdanPatterson.KPLinearCutoffLimit

/-! # Constant terms of the rank-two cutoff periods -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory Filter Global
open scoped _root_.Topology

/-- Multiplying a continuous spectral contribution by a constant rescales its densities. -/
theorem LineTrace.scale {A : Type} {T : List (A × ℕ × ℤ) → ℂ} (h : LineTrace T) (a : ℂ) :
    LineTrace (fun l => a * T l) := by
  obtain ⟨I,v,d,hv,hd,hs,he⟩ := h
  refine ⟨I,v,fun i s => a * d i s,hv,fun i => (hd i).const_mul a,?_,fun l => ?_⟩
  · simp_rw [norm_mul, integral_const_mul]
    exact hs.mul_left _
  · apply ((he l).mul_left a).congr_fun
    intro i
    simp_rw [mul_left_comm (word l _) a, integral_const_mul]

variable {K : Type} [Field K] [NumberField K] (V : Finset (FinitePlace K))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- Removing a linear divergence for each word leaves the prescribed discrete
trace plus one common correction on unitary lines and fixed pairs. -/
def SpectralAsymptotic (T : Words → ℂ) (P : ℝ → Words → ℂ) : Prop :=
  ∃ t : Words → ℂ, SpectralCorrection V t ∧ ∀ l, ∃ a : ℂ,
    Tendsto (fun R => P R l - (R : ℂ) * a) atTop (𝓝 (T l + t l))

variable {V} {T U : List ({v // v ∉ V} × ℕ × ℤ) → ℂ}
    {P Q : ℝ → List ({v // v ∉ V} × ℕ × ℤ) → ℂ}

theorem SpectralCorrection.scale (h : SpectralCorrection V T) (a : ℂ) :
    SpectralCorrection V (fun l => a * T l) := by
  obtain ⟨c,t,ht,hc⟩ := h
  refine ⟨fun j => a * c j,_,ht.scale a,fun l => ?_⟩
  rw [← mul_sub]
  exact ((hc l).mul_left a).congr_fun fun _ => mul_left_comm _ _ _

theorem SpectralAsymptotic.scale (h : SpectralAsymptotic V T P) (a : ℂ) :
    SpectralAsymptotic V (fun l => a * T l) (fun R l => a * P R l) := by
  obtain ⟨t,ht,h⟩ := h
  refine ⟨_,ht.scale a,fun l => ?_⟩
  obtain ⟨b,hb⟩ := h l
  refine ⟨a * b,?_⟩
  rw [← mul_add]
  exact (hb.const_mul a).congr' (Eventually.of_forall fun _ => by ring)

theorem SpectralAsymptotic.sub (h : SpectralAsymptotic V T P) (g : SpectralAsymptotic V U Q) :
    SpectralAsymptotic V (fun l => T l - U l) (fun R l => P R l - Q R l) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  refine ⟨_,ht.sub hu,fun l => ?_⟩
  obtain ⟨a,ha⟩ := h l
  obtain ⟨b,hb⟩ := g l
  refine ⟨a-b,?_⟩
  rw [← add_sub_add_comm]
  exact (ha.sub hb).congr' (Eventually.of_forall fun _ => by ring)

/-- A cutoff expansion with an error tending to zero in the discrete term,
a continuous contribution and a fixed summable family. -/
theorem SpectralAsymptotic.of_expansion {I : Type} {z : I → W → Pair} {c : I → ℂ}
    {D J : ℝ → Words → ℂ} (hd : ∀ l, Tendsto (fun R => D R l) atTop (𝓝 (T l)))
    (hj : LineAsymptotic atTop id J)
    (hz : ∀ i w, Hermitian (z i w) ∧ ‖trace (z i w)‖ ≤ 2)
    (hp : ∀ i, IsHeckePair V (z i)) (hc : Summable c)
    (he : ∀ l R, D R l + J R l + (∑' i, word l (z i) * c i) = P R l) :
    SpectralAsymptotic V T P := by
  obtain ⟨t,ht,hj⟩ := hj
  refine ⟨_,ht.correction.add (SpectralCorrection.fixed hz hp hc),fun l => ?_⟩
  obtain ⟨a,ha⟩ := hj l
  refine ⟨a,?_⟩
  apply ((hd l).add (ha.add tendsto_const_nhds)).congr'
  exact Eventually.of_forall fun R => by simp only [id, ← he l R]; ring

private theorem affine_zero {b a : ℂ} (h : Tendsto (fun R : ℝ => (R : ℂ) * a) atTop (𝓝 b)) : b = 0 := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have h0 : Tendsto (fun _ : ℝ => a) atTop (𝓝 (0 : ℂ)) := by
    have hm : Tendsto (fun R : ℝ => ((R : ℂ)⁻¹) * ((R : ℂ) * a)) atTop (𝓝 (0 : ℂ)) := by
      simpa using hi.mul h
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hR.ne')]
  have ha : a = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  exact tendsto_nhds_unique h (by simp [ha])

/-- The geometric difference may have its own slope and spectral correction. -/
theorem SpectralAsymptotic.compare (h : SpectralAsymptotic V T P) (g : SpectralAsymptotic V U Q)
    (he : SpectralAsymptotic V 0 (fun R l => P R l - Q R l)) :
    SpectralCorrection V (fun l => T l - U l) := by
  obtain ⟨t,ht,h⟩ := h.sub g
  obtain ⟨u,hu,he⟩ := he
  suffices hh : (fun l => T l - U l) = fun l => u l - t l from hh.symm ▸ hu.sub ht
  funext l
  obtain ⟨a,ha⟩ := h l
  obtain ⟨b,hb⟩ := he l
  have h0 := affine_zero (a := b-a) ((ha.sub hb).congr' (Eventually.of_forall fun _ => by ring))
  rw [Pi.zero_apply] at h0
  linear_combination h0

end Langlands.KazhdanPatterson.RankTwoMoments
