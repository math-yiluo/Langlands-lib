import Langlands.Global.HermitianAxisLevel
import Langlands.Global.FiberChart

/-! # Compact open fiber charts at the two frame vectors -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Langlands.Shimura Set MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
local notation "V" => (D × D × D)

namespace FrameAxis
variable (s : FrameAxis) (σ : AlgebraInvolution R D) (a : Dˣ) (c e : R)

/-- The corrected displacement test for an orbit. -/
def orbitTest {I : AddSubgroup D} (H : IsFrameCongruenceLevel σ a.val I) : Set V :=
  {x | s.deviation σ a e x = 0 ∧ s.complementVector a e x ∈ s.complementOrbit H e}

theorem deviation_symmetric (ha : σ a.val = a.val) (x : V) :
    σ (s.deviation σ a e x) = s.deviation σ a e x := by
  have hi : σ (↑a⁻¹ : D) = (↑a⁻¹ : D) := by
    rw [← σ.units_val,σ.units_inv,show σ.units a = a from Units.ext ha]
  rw [deviation,σ.apply_add,σ.apply_add,σ.apply_apply,framePair_swap σ _ hi,add_comm (s.coord x)]

variable [TopologicalSpace D] [IsTopologicalRing D]

/-- Weight the first entry by the coefficient. This linear part is common to both axes. -/
def weight (a : Dˣ) : V ≃ₜ+ V where
  toAddEquiv := (frameDisplacement a).symm
  continuous_toFun := by change Continuous (fun x : V => (a.val * x.1,x.2)); fun_prop
  continuous_invFun := by change Continuous (fun x : V => ((↑a⁻¹ : D) * x.1,x.2)); fun_prop

/-- Translate the axis vector to zero and weight the first entry. -/
def raw : V ≃ₜ V := (Homeomorph.addLeft (-s.vector)).trans (weight a).toHomeomorph

theorem displaced_raw (v : V) : s.vector + frameDisplacement a (s.raw a v) = v := by
  change s.vector + frameDisplacement a ((frameDisplacement a).symm (-s.vector + v)) = v
  rw [AddEquiv.apply_symm_apply,add_neg_cancel_left]

/-- The full change to corrected coordinates. -/
def corrected (v : V) : V := s.raw a v + s.correction σ a c e (s.raw a v)

theorem norm_corrected_raw (ha : σ a.val = a.val) (hc : c+c = 1) (he : e*e = e) (v : V) :
    framePair σ a.val v v = s.level a.val + s.deviation σ a e (s.corrected σ a c e v) := by
  have h := s.norm_corrected σ a ha hc he (s.raw a v)
  rwa [s.displaced_raw] at h

variable [ContinuousConstSMul R D]

theorem continuous_deviation (hσ : Continuous σ) : Continuous (s.deviation σ a e) := by
  cases s <;> unfold deviation coord framePair <;> dsimp <;> fun_prop

theorem measurableSet_orbitTest [MeasurableSpace D] [BorelSpace D] [T2Space D]
    [SecondCountableTopology D] (hσ : Continuous σ) {I : AddSubgroup D}
    (H : IsFrameCongruenceLevel σ a.val I) (hk : IsCompact (s.orbit H)) :
    MeasurableSet (s.orbitTest σ a e H) := by
  have ht : IsCompact (s.complementOrbit H e) := hk.image (continuous_const_smul _)
  have hf : Continuous (s.complementVector a e : V → V) := by
    unfold complementVector frameDisplacement; dsimp; fun_prop
  exact ((isClosed_eq (s.continuous_deviation σ a e hσ) continuous_const).inter
    (ht.isClosed.preimage hf)).measurableSet

end FrameAxis

variable [TopologicalSpace D] {σ : AlgebraInvolution R D} {a d b : Dˣ} {c e : R}
    {I : AddSubgroup D} {J : ℕ → AddSubgroup D} (s : FrameAxis)

namespace IsComplementFrameTwist

omit [TopologicalSpace D] in
theorem preimage_orbitTest (h : IsComplementFrameTwist σ a d b e I)
    (H : IsFrameCongruenceLevel σ a.val I) (K : IsFrameCongruenceLevel σ d.val I) :
    s.twistCube σ b ⁻¹' s.orbitTest σ d e K = s.orbitTest σ a e H := by
  ext x
  simp only [FrameAxis.orbitTest,mem_preimage,mem_ofPred_eq,h.deviation_twistCube,
    AddEquiv.map_eq_zero_iff,h.mem_complement_iff s H K]

end IsComplementFrameTwist

namespace IsFrameFiltrationAt
variable [IsTopologicalRing D] (h : IsFrameFiltrationAt σ a c e I J)
include h

theorem preimage_orbitTest [T2Space D] (H : IsFrameCongruenceLevel σ a.val I) :
    s.corrected σ a c e ⁻¹' s.orbitTest σ a e H ∩
      s.raw a ⁻¹' (frameCube I : Set V) = s.orbit H := by
  ext v
  have hv := h.displaced_mem_orbit_iff H s (s.raw a v)
  rw [s.displaced_raw] at hv
  exact (and_comm.trans hv.symm)

variable [ContinuousConstSMul R D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The scale factors of the chart come from weighting the source and comparing
level measures. Neither depends on the choice of vector. -/
theorem fiberChart (hσ : Continuous σ) (hc : IsCompact (I : Set D)) (ho : IsOpen (I : Set D))
    (L : D →+ Y) (μ ω : Measure V) [μ.IsAddHaarMeasure] [ω.IsAddHaarMeasure]
    (ρ κ : Measure Y) [ρ.IsAddHaarMeasure] {m n : ℝ≥0}
    (hm : μ.map (FrameAxis.weight a) = m • ω) (hn : ρ = n • κ) (hm0 : m ≠ 0) :
    IsFiberChart (fun v => L (framePair σ a.val v v)) μ ρ
      (s.raw a ⁻¹' (frameCube I : Set V)) (s.corrected σ a c e)
      (Homeomorph.addLeft (-L (s.level a.val))) (fun x => L (s.deviation σ a e x))
      (ω.restrict (frameCube I)) κ m n := by
  have h₁ : IsCompact (frameCube I : Set V) := hc.prod (hc.prod hc)
  have h₂ : IsOpen (frameCube I : Set V) := ho.prod (ho.prod ho)
  have ht := (h.changeOfVariables hσ s ω hc).2
  have hT : Continuous (fun x => x + s.correction σ a c e x) :=
    continuous_id.add (h.perturbation hσ s).continuous
  refine ⟨(s.raw a).isCompact_preimage.mpr h₁,h₂.preimage (s.raw a).continuous,
    hT.comp (s.raw a).continuous,?_,?_,?_,hm0⟩
  · intro v _
    change _ = -L (s.level a.val) + L (framePair σ a.val v v)
    rw [s.norm_corrected_raw σ a c e h.symm h.half h.idem,map_add,neg_add_cancel_left]
  · have hr : MeasurePreserving (s.raw a) μ (m • ω) := by
      exact (show MeasurePreserving (FrameAxis.weight a) μ (m • ω) from
        ⟨(FrameAxis.weight a).continuous.measurable,hm⟩).comp (measurePreserving_add_left μ (-s.vector))
    have he := (hr.restrict_preimage h₁.measurableSet).map_eq
    rw [Measure.restrict_smul] at he
    change Measure.map ((fun x => x + s.correction σ a c e x) ∘ s.raw a) _ = _
    rw [← map_map ht.measurable (s.raw a).continuous.measurable,he,
      Measure.map_smul _ ht.measurable.aemeasurable,ht.map_eq]
  · exact (measurePreserving_add_left ρ _).map_eq.trans hn

end IsFrameFiltrationAt
end Langlands.Global.WeilSiegel
