import Langlands.Representation.RealReductive.IndexFunctionFromRegularizedMeasureProof
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.RealReductive.IntegratedOperator
import Mathlib.MeasureTheory.Group.Measure

/-!
# Transport of integrated operators and traces between equal subgroups

Let `H` and `H'` be subgroups of a topological group `G` and `e : H ≃ₜ* H'` an isomorphism of
topological groups compatible with the inclusions into `G` (for instance the identity, when
`H = H'` as subgroups). Integrated operators and traces over `H` for a measure `μ` are those
over `H'` for the image measure `e_* μ` (`HasIntegratedOperator.map_equiv`,
`HasTraceOn.map_equiv`), and `e_* μ` is a Haar measure when `μ` is one. For `H = H'` as
subgroups, `Subgroup.continuousMulEquivOfEq` supplies `e`.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.RealReductive

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **The identity between equal subgroups** as an isomorphism of topological groups. -/
def Subgroup.continuousMulEquivOfEq {H H' : Subgroup G} (h : H = H') : H ≃ₜ* H' where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp] theorem Subgroup.coe_continuousMulEquivOfEq_apply {H H' : Subgroup G} (h : H = H')
    (x : H) : ((Subgroup.continuousMulEquivOfEq h x : H') : G) = x :=
  rfl

section Zero

variable {π : G →* (V →L[ℂ] V)} {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H}

/-- The zero function integrates to the zero operator. -/
theorem hasIntegratedOperator_zero : HasIntegratedOperator π H μ 0 0 := fun x => by
  simp only [Pi.zero_apply, zero_smul, integral_zero, zero_apply, and_true]
  exact integrable_zero _ _ _

end Zero

variable {H H' : Subgroup G} [MeasurableSpace H] [BorelSpace H] [MeasurableSpace H']
  [BorelSpace H'] (e : H ≃ₜ* H') (he : ∀ x : H, (e x : G) = x)
  {π : G →* (V →L[ℂ] V)} {μ : Measure H} {f : G → ℂ}

/-- A trace over `H` depends on the function only through its values on `H`. -/
theorem HasTraceOn.congr_subgroup {f' : G → ℂ} (hff : ∀ h : H, f (h : G) = f' (h : G)) {c : ℂ}
    (hc : HasTraceOn π H μ f c) : HasTraceOn π H μ f' c := by
  obtain ⟨T, hT, hTc, hTi⟩ := hc
  refine ⟨T, hT, hTc, fun x => ?_⟩
  have hfun : (fun h : H => f' (h : G) • π (h : G) x) = fun h : H => f (h : G) • π (h : G) x :=
    funext fun h => by rw [hff h]
  rw [hfun]
  exact hTi x

include he in
/-- Integrated operators over `H` for `μ` are integrated operators over `H'` for `e_* μ`. -/
theorem HasIntegratedOperator.map_equiv {T : V →L[ℂ] V}
    (hT : HasIntegratedOperator π H μ f T) :
    HasIntegratedOperator π H' (μ.map e) f T := by
  let e' : H ≃ᵐ H' := e.toHomeomorph.toMeasurableEquiv
  have hmap : μ.map e = μ.map e' := rfl
  intro x
  have hcomp : ((fun h : H' => f (h : G) • π (h : G) x) ∘ e') =
      fun h : H => f (h : G) • π (h : G) x := by
    funext h
    simp only [Function.comp_apply]
    change f (e h : G) • π (e h : G) x = _
    rw [he]
  refine ⟨?_, ?_⟩
  · rw [hmap, integrable_map_equiv e', hcomp]
    exact (hT x).1
  · rw [hmap, integral_map_equiv e']
    exact (hT x).2.trans (congrArg (fun g => ∫ h, g h ∂μ) hcomp.symm)

include he in
/-- Traces over `H` for `μ` are traces over `H'` for `e_* μ`. -/
theorem HasTraceOn.map_equiv {c : ℂ} (hc : HasTraceOn π H μ f c) :
    HasTraceOn π H' (μ.map e) f c := by
  obtain ⟨T, hT, rfl, hTi⟩ := hc
  exact ⟨T, hT, rfl, hTi.map_equiv e he⟩

include he in
/-- Traces over `H'` for `e_* μ` are traces over `H` for `μ`. -/
theorem HasTraceOn.of_map_equiv {c : ℂ} (hc : HasTraceOn π H' (μ.map e) f c) :
    HasTraceOn π H μ f c := by
  have he' : ∀ x : H', (e.symm x : G) = x := fun x => by
    rw [← he (e.symm x), ContinuousMulEquiv.apply_symm_apply]
  have h := hc.map_equiv e.symm he'
  have hid : (μ.map e).map e.symm = μ := by
    have hs : Measurable (e.symm : H' → H) := e.symm.continuous.measurable
    have he1 : Measurable (e : H → H') := e.continuous.measurable
    rw [Measure.map_map hs he1]
    have : ((e.symm : H' → H) ∘ (e : H → H')) = id := funext fun x => e.symm_apply_apply x
    rw [this, Measure.map_id]
  rwa [hid] at h

end Langlands.RealReductive
