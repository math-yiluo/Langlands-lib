import Langlands.Endoscopy.Generic.OrbitCalibration
import Langlands.Endoscopy.Generic.PrincipalAdjointProof

/-! # Haar scaling and calibration by orbital integration -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Tempered MulAction
  QuotientIntegration ActionOrbital
open scoped NNReal

universe g y

namespace OrbitCalibration

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {Y : Type y} [TopologicalSpace Y] [MulAction G Y]

private theorem changeVariables (A B : OrbitTerm μ Y) (c : G ≃ₜ* G) (h : G)
    (E : Y → Y) (ha : ∀ j : G, E (j • A.x) = c j • E A.x) (hx : E A.x = h⁻¹ • B.x)
    (d : ℝ≥0) (e : LeftQuotient (stabilizer G A.x) ≃ₜ LeftQuotient (stabilizer G B.x))
    (he : letI := A.space; letI := B.space; MeasurePreserving e A.ν (d • B.ν))
    (hmk : ∀ j, e (Quotient.mk _ j) = Quotient.mk _ (h * c j))
    (f g : SchwartzBruhat Y) (hf : ∀ y ∈ orbit G A.x, f y = g (E y)) :
    A.integral f = (d : ℂ) * B.integral g := by
  let := A.space
  let := A.borel
  let := B.space
  let := B.borel
  have hi : (∫ q, orbitFunction G B.x g q ∂(d • B.ν)) = (d : ℂ) * B.integral g := by
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rfl
  rw [← hi, ← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  change (∫ q, orbitFunction G A.x f q ∂A.ν) = _
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h j =>
    rw [hmk]
    change f (j⁻¹ • A.x) = g ((h * c j)⁻¹ • B.x)
    rw [hf _ (mem_orbit _ _), ha, hx, map_inv, mul_inv_rev, mul_smul]

private theorem conjugation [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (A B : OrbitTerm μ Y) (c : G ≃ₜ* G) (h : G) (E : Y → Y) (hc : μ.map c = μ)
    (hi : Function.Injective E) (ha : ∀ j : G, E (j • A.x) = c j • E A.x)
    (hx : E A.x = h⁻¹ • B.x) :
    ∃ α : G ≃ₜ* G, (∀ j, α j ∈ stabilizer G B.x ↔ j ∈ stabilizer G A.x) ∧
      (∀ j, α j * h = h * c j) ∧ μ.map α = μ := by
  let β : G ≃ₜ* G :=
    { MulAut.conj h with
      continuous_toFun := by change Continuous (fun j => h * j * h⁻¹); fun_prop
      continuous_invFun := by change Continuous (fun j => h⁻¹ * j * h); fun_prop }
  let α := c.trans β
  have hα (j : G) : α j = h * c j * h⁻¹ := rfl
  refine ⟨α,?_,fun j => by rw [hα, mul_assoc, inv_mul_cancel, mul_one],?_⟩
  · intro j
    have hin : E (j • A.x) = E A.x ↔ j • A.x = A.x := hi.eq_iff
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hin, ha, hx, hα,
      mul_smul, mul_smul, smul_eq_iff_eq_inv_smul h]
  · have hmeas : Measurable c := c.continuous.measurable
    change μ.map ((fun j : G => j * h⁻¹) ∘ ((fun j => h * j) ∘ c)) = μ
    rw [← Measure.map_map (measurable_mul_const _) ((measurable_const_mul _).comp hmeas),
      ← Measure.map_map (measurable_const_mul _) hmeas, hc,
      map_mul_left_eq_self, map_mul_right_eq_self]

end OrbitCalibration

open OrbitCalibration

set_option maxHeartbeats 600000 in
theorem orbitCalibration : OrbitCalibrationStatement.{g,y} := by
  intro G _ _ _ _ _ _ _ μ _ _ Y _ _ _ _ A B c h E hc hi ha hx
  let := A.space
  let := A.borel
  let := B.space
  let := B.borel
  let H := stabilizer G A.x
  let K := stabilizer G B.x
  have hk : IsClosed (K : Set G) := isClosed_eq
    (continuous_id.smul (continuous_const (y := B.x))) continuous_const
  let _ : LocallyCompactSpace K := hk.locallyCompactSpace
  let _ : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨α,hα,hconj,hμ⟩ := conjugation A B c h E hc hi ha hx
  obtain ⟨mH,bH,_,ds,hs,hs',hA⟩ := A.compatible
  obtain ⟨mK,bK,_,dt,ht,ht',hB⟩ := B.compatible
  let β := subgroupContinuousMulEquiv α H K hα
  let q : LeftQuotient H ≃ₜ LeftQuotient K :=
    Homeomorph.Quotient.congr α.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ H ↔ α y * (α x)⁻¹ ∈ K
      rw [← map_inv, ← map_mul, hα])
  have hp := isCompatible_map_equiv α H K β (fun _ => rfl) q (fun _ => rfl) μ ds A.ν hA
  rw [hμ] at hp
  have : (ds.map β).IsHaarMeasure := β.isHaarMeasure_map ds
  have : (ds.map β).IsMulRightInvariant := isMulRightInvariant_map β ds
  let d := haarScalarFactor dt (ds.map β)
  have hd : d ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  have hdt : dt = d • ds.map β := isMulLeftInvariant_eq_smul _ _
  have hq := hp.smul_eq_smul hk hB (a := 1) (one_smul _ _).symm hdt
  rw [one_smul] at hq
  have hpres : MeasurePreserving q A.ν (d • B.ν) := ⟨q.continuous.measurable,hq.symm⟩
  let e := q.trans (rightTranslate K h)
  have he : MeasurePreserving e A.ν (d • B.ν) :=
    ((hB.right_invariant h).smul_measure d).comp hpres
  have hmk (j : G) : e (Quotient.mk _ j) = Quotient.mk _ (h * c j) := by
    change Quotient.mk _ (α j * h) = _
    rw [hconj]
  refine ⟨d,hd,?_⟩
  intro f g hf
  have hfg := changeVariables A B c h E ha hx d e he hmk f g hf
  refine ⟨hfg,fun hg => ⟨?_,?_⟩⟩
  · intro htr
    obtain ⟨e',he',hmk'⟩ := htr.measure
    have h1 : MeasurePreserving e' A.ν ((1 : ℝ≥0) • B.ν) := by simpa using he'
    simpa using changeVariables A B c h E ha hx 1 e' h1 hmk' f g hf
  · intro heq
    have h1 : (d : ℂ) = 1 := mul_right_cancel₀ hg (hfg.symm.trans (heq.trans (one_mul _).symm))
    have hd1 : d = 1 := by exact_mod_cast h1
    rw [hd1, one_smul] at hdt
    exact ⟨hk,α,hα,hconj,hμ,mH,bH,mK,bK,ds,hs,hs',dt,ht,ht',hdt.symm,hA,hB⟩

end Langlands.Endoscopy.Generic
