import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Transport of the parabolic Jacobian along a Levi orbit -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory
open scoped NNReal ENNReal

universe u v w z

namespace ParabolicChart

section Haar
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
  (μ : Measure H) [μ.IsHaarMeasure]

/-- A scaling identity holds in every Haar normalization. -/
theorem change_haar (ν : Measure H) [ν.IsHaarMeasure] {f : H → H} {c : ℝ≥0∞}
    (hm : Measurable f) (hf : μ.map f = c • μ) : ν.map f = c • ν := by
  rw [Measure.isMulLeftInvariant_eq_smul ν μ, Measure.map_smul _ hm.aemeasurable, hf, smul_comm]

/-- Conjugating a continuous map by a topological group automorphism preserves its scaling. -/
theorem conjugate_scale (e : H ≃ₜ* H) {f g : H → H} {c : ℝ≥0∞}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, g (e x) = e (f x))
    (hμ : μ.map f = c • μ) : μ.map g = c • μ := by
  let ν := μ.map e.symm
  have : ν.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have me : Measurable e := e.continuous.measurable
  have ms : Measurable e.symm := e.symm.continuous.measurable
  have hν : ν.map e = μ := by
    unfold ν
    rw [Measure.map_map me ms, show e ∘ e.symm = id from funext e.apply_symm_apply,
      Measure.map_id]
  have he : g ∘ e = e ∘ f := funext h
  rw [← hν, Measure.map_map hg.measurable me, he,
    ← Measure.map_map me hf.measurable, change_haar μ ν hf.measurable hμ,
    Measure.map_smul _ me.aemeasurable]

omit [SecondCountableTopology H] [BorelSpace H] [IsTopologicalGroup H] in
/-- The scale is determined by evaluating on a compact neighborhood of the identity. -/
theorem scale_unique {a b : ℝ≥0} (h : (a : ℝ≥0∞)⁻¹ • μ = (b : ℝ≥0∞)⁻¹ • μ) : a = b := by
  obtain ⟨D, hD, h1⟩ := exists_compact_mem_nhds (1 : H)
  apply ENNReal.coe_injective
  apply inv_injective
  apply (ENNReal.mul_left_inj (μ.measure_pos_of_mem_nhds h1).ne' hD.measure_lt_top.ne).mp
  exact congrArg (fun ν : Measure H => ν D) h

end Haar

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

omit [BorelSpace G] [IsTopologicalGroup M] [IsTopologicalGroup G] in
/-- The change of origin by `m⁻¹` induces conjugation by `i(m)⁻¹` on the radical. -/
theorem exists_adU_intertwiner (p : Y) (m : M) :
    ∃ e : P.U ≃ₜ* P.U, ∀ u, P.adU (C.conj m p) (e u) = e (P.adU p u) := by
  let q := C.left m⁻¹ p
  let e := (P.adU p).symm.trans (P.adU q)
  have he (u : P.U) : e (P.adU p u) = P.adU q u := by
    change P.adU q ((P.adU p).symm (P.adU p u)) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hm (u : P.U) : P.i m * (e u).val = u.val * P.i m := by
    obtain ⟨v, rfl⟩ := (P.adU p).surjective u
    rw [he, P.restrict, P.restrict, show P.j q = B.left (P.i m⁻¹) (P.j p) from P.left _ _,
      B.ad_left, MulEquiv.trans_apply, MulAut.conj_apply, map_inv, inv_inv]
    group
  refine ⟨e, fun u => ?_⟩
  rw [he]
  apply Subtype.ext
  rw [P.restrict, P.restrict, show C.conj m p = C.right q m from rfl, P.right]
  apply (B.left_bijective (B.right (P.j q) (P.i m))).injective
  change B.left _ _ = B.left _ _
  rw [← B.right_eq_left_ad, ← B.right_mul, hm, B.right_mul, B.right_eq_left_ad (P.j q) u.val,
    B.commute]

omit [IsTopologicalGroup M] in
theorem jacobian_of_map [LocallyCompactSpace P.U] [SecondCountableTopology P.U]
    (p : Y) (a : ℝ≥0) (ha : 0 < a)
    (h : P.du.map (P.commutator p) = (a : ℝ≥0∞)⁻¹ • P.du) : P.Jacobian p a := by
  refine ⟨ha, fun m => ?_⟩
  obtain ⟨e, he⟩ := P.exists_adU_intertwiner p m
  constructor
  · have hc (y : Y) : Continuous (P.commutator y) := by unfold commutator; fun_prop
    refine conjugate_scale P.du e (hc _) (hc _) (fun u => ?_) h
    unfold commutator
    rw [map_mul, ← map_inv]
    congr 1
    apply (P.adU (C.conj m p)).injective
    rw [ContinuousMulEquiv.apply_symm_apply, he, ContinuousMulEquiv.apply_symm_apply]
  · have eq := (P.modulus (C.conj m p)).symm.trans
      (conjugate_scale P.du e (P.adU p).continuous (P.adU _).continuous he (P.modulus p))
    apply (sq_eq_sq₀ zero_le zero_le).mp
    apply scale_unique P.du
    simpa only [ENNReal.coe_pow] using eq

end ParabolicChart
end Langlands.Endoscopy.SimultaneousTransfer
