import Langlands.Representation.RealReductive.BiKFiniteTrace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Compact

/-! # Invariant cutoffs on a finite-dimensional translate space -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Pointwise Topology

namespace Langlands.RealReductive.OrderZero

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K]
  (j : K →* H) (hj : Continuous j)

include hj in
/-- The left translates, indexed by the original compact group, yield a finite
representation with continuous coefficients and an equivariant evaluation map. -/
theorem translate_space {f : H → ℂ} (hf : Continuous f)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : K × K => fun g : H => f (j k.1 * g * j k.2)))) :
    ∃ (E : Submodule ℂ (H → ℂ)) (η : Representation ℂ K E),
      FiniteDimensional ℂ E ∧ (∀ (x : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (η k x)) ∧
      (∀ x : E, Continuous (x : H → ℂ)) ∧
      (∀ k (x : E) g, (η k x : H → ℂ) g = (x : H → ℂ) ((j k)⁻¹ * g)) ∧ f ∈ E := by
  let E := leftTranslateSpan j.range f
  let η := (leftTranslateRep j.range f).comp j.rangeRestrict
  have hE : FiniteDimensional ℂ E := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
      fun k : K × K => fun g : H => f (j k.1 * g * j k.2)))
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_, k, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(k⁻¹, 1), by simp⟩
  have hc (x : E) : Continuous (x : H → ℂ) := by
    obtain ⟨x, hx⟩ := x
    change Continuous x
    change x ∈ leftTranslateSpan j.range f at hx
    unfold leftTranslateSpan at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact hf.comp (continuous_const.mul continuous_id)
    | zero => exact continuous_const
    | add _ _ _ _ hy hz => exact hy.add hz
    | smul a _ _ hy => exact hy.const_smul a
  refine ⟨E, η, hE, ?_, hc, fun _ _ _ => rfl, Submodule.subset_span ⟨1, by simp⟩⟩
  intro x ℓ
  have hm : ℓ ∈ Submodule.span ℂ (Set.range fun g : H =>
      (LinearMap.proj g ∘ₗ E.subtype : Module.Dual ℂ E)) := by
    rw [span_range_eval_eq_top]
    trivial
  induction hm using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨g, rfl⟩ := hl
    exact (hc x).comp (hj.inv.mul continuous_const)
  | zero => exact continuous_const
  | add _ _ _ _ hl hm => exact hl.add hm
  | smul a _ _ hl => exact hl.const_smul a

variable [CompactSpace K] [LocallyCompactSpace H] [SecondCountableTopology H]

include hj in
omit [SecondCountableTopology H] in
private theorem cutoff (S : Set H) (hS : IsCompact S) :
    ∃ c : H → ℂ, Continuous c ∧ HasCompactSupport c ∧ (∀ y, ‖c y‖ ≤ 1) ∧
      (∀ k y, c (j k * y) = c y) ∧ ∀ y ∈ S, c y = 1 := by
  obtain ⟨b,hb,hbc,_,hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hS
    isOpen_univ (subset_univ _)
  let A : C(H × K, ℝ) := ⟨fun p => b (j p.2 * p.1),
    b.continuous.comp ((hj.comp continuous_snd).mul continuous_fst)⟩
  let B := A.curry
  have hB (y) : ‖B y‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun k => by
    change ‖b (j k * y)‖ ≤ 1
    rw [Real.norm_of_nonneg (hr _).1]
    exact (hr _).2
  refine ⟨fun y => (‖B y‖ : ℂ), Complex.continuous_ofReal.comp B.continuous.norm,
    HasCompactSupport.intro ((isCompact_range hj).inv.mul hbc) ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hz : B y = 0 := by
      ext k
      exact image_eq_zero_of_notMem_tsupport (f := b) (x := j k * y) (fun h =>
        hy ⟨(j k)⁻¹, by simp, j k * y, h,
          inv_mul_cancel_left _ _⟩)
    simp [hz]
  · intro y
    simpa using hB y
  · intro k y
    apply congrArg Complex.ofReal
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun l => ?_
      simpa [B,A,map_mul,mul_assoc] using (B y).norm_coe_le_norm (l*k)
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun l => ?_
      simpa [B,A,map_mul,mul_assoc] using (B (j k * y)).norm_coe_le_norm (l*k⁻¹)
  · intro y hy
    have h : 1 ≤ ‖B y‖ := by simpa [B,A,hb hy] using (B y).norm_coe_le_norm 1
    simp [le_antisymm (hB y) h]

include hj in
/-- Compact cutoffs invariant under the left action preserve the whole translate
space and allow passage to any absolutely convergent pairing. -/
theorem pairing_zero [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {D : H → ℂ}
    {E : Submodule ℂ (H → ℂ)} (η : Representation ℂ K E)
    (hc : ∀ x : E, Continuous (x : H → ℂ))
    (he : ∀ k (x : E) g, (η k x : H → ℂ) g = (x : H → ℂ) ((j k)⁻¹ * g))
    (hz : ∀ F : E →ₗ[ℂ] (H → ℂ), (∀ x, Continuous (F x) ∧ HasCompactSupport (F x)) →
      (∀ k x g, F (η k x) g = F x ((j k)⁻¹ * g)) → ∀ x, (∫ g, F x g * D g ∂μ) = 0)
    {f : H → ℂ} (hf : f ∈ E) (hi : Integrable (fun g => f g * D g) μ) :
    (∫ g, f g * D g ∂μ) = 0 := by
  let S := CompactExhaustion.choice H
  choose c hcc hcs hb heq h1 using fun n => cutoff j hj (S n) (S.isCompact n)
  have hzero (n : ℕ) : (∫ g, c n g * (f g * D g) ∂μ) = 0 := by
    let F : E →ₗ[ℂ] (H → ℂ) :=
      { toFun := fun x g => c n g * (x : H → ℂ) g
        map_add' := fun x y => by ext; simp [mul_add]
        map_smul' := fun a x => by ext; simp [mul_left_comm] }
    simp_rw [← mul_assoc]
    refine hz F (fun x => ⟨(hcc n).mul (hc x), (hcs n).mul_right⟩) ?_ ⟨f,hf⟩
    intro k x g
    change c n g * (η k x : H → ℂ) g = c n _ * _
    rw [he, ← map_inv, heq]
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n g => c n g * (f g * D g)) (f := fun g => f g * D g)
    (fun g => ‖f g * D g‖) (fun n => (hcc n).aestronglyMeasurable.mul hi.1) hi.norm
    (fun n => Eventually.of_forall fun g => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb n g))
    (Eventually.of_forall fun g => by
      obtain ⟨m, hm⟩ := S.exists_mem g
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [h1 n g (S.subset hn hm), one_mul])
  simp_rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Langlands.RealReductive.OrderZero
