import Langlands.Covering.KazhdanPatterson.KPTraceCutOperator
import Langlands.Analysis.TraceClassIdealProof

/-! # Central projection of a cut operator -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula QuotientIntegration Analysis Analysis.OperatorIdeals
namespace KPTraceCentralTest
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Γ : Subgroup G} [DiscreteTopology Γ] (s : KPTraceCentralTest Γ)
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : Representation ℂ G E)
open scoped _root_.InnerProductSpace ComplexConjugate

/-- The subspace on which the centre acts through the character of the test. -/
def centralSpace : Submodule ℂ E where
  carrier := {x | ∀ z : Subgroup.center G, π z.val x = (s.ω z : ℂ) • x}
  zero_mem' := fun z => by simp
  add_mem' := fun {x y} hx hy z => by rw [map_add, hx z, hy z, smul_add]
  smul_mem' := fun c x hx z => by rw [map_smul, hx z, smul_comm]

omit [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [DiscreteTopology Γ] [CompleteSpace E] in
theorem isClosed_centralSpace (hn : ∀ g x, ‖π g x‖ = ‖x‖) :
    IsClosed (s.centralSpace π : Set E) := by
  change IsClosed {x | ∀ z : Subgroup.center G, π z.val x = (s.ω z : ℂ) • x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq
    (show Continuous (π z.val) from (⟨π z.val, hn z.val⟩ : E →ₗᵢ[ℂ] E).continuous)
    (continuous_const.smul continuous_id)

variable {s μ π} {T A : E →L[ℂ] E}

omit [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [DiscreteTopology Γ] [CompleteSpace E] in
private theorem translate_inner (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    {y : E} (hy : y ∈ s.centralSpace π) (x : E) (z : Subgroup.center G) (g : G) :
    (s.ω z : ℂ) * ⟪y, π (z.val⁻¹ * g) x⟫_ℂ = ⟪y, π g x⟫_ℂ := by
  by_cases h : y = 0
  · simp [h]
  have he (v : E) : ⟪π z.val y, π z.val v⟫_ℂ = ⟪y, v⟫_ℂ :=
    (⟨π z.val, hn z.val⟩ : E →ₗᵢ[ℂ] E).inner_map_map y v
  have hu := he y
  rw [hy z, inner_smul_left, inner_smul_right, ← mul_assoc] at hu
  have hu' : (s.ω z : ℂ) * conj (s.ω z : ℂ) = 1 := by
    rw [mul_comm]
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr h) (hu.trans (one_mul _).symm)
  rw [← he (π (z.val⁻¹ * g) x), hy z, inner_smul_left, ← mul_assoc, hu', one_mul]
  have hm : π z.val (π (z.val⁻¹ * g) x) = π g x := by
    change (π z.val * π (z.val⁻¹ * g)) x = _
    rw [← map_mul, mul_inv_cancel_left]
  rw [hm]

theorem RealizesCut.inner (hT : s.RealizesCut μ π T)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    (hA : ∀ x, A x = ∫ g, s.f g • π g x ∂μ) (x : E) {y : E} (hy : y ∈ s.centralSpace π) :
    ⟪y, T x⟫_ℂ = (∫ z, s.w z ∂s.μ) * ⟪y, A x⟫_ℂ := by
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  let := s.finite
  obtain ⟨hc', hf⟩ := kpTraceCutoffAverage_compact (Γ.subgroupOf (Subgroup.center G))
    (Subgroup.center G).subtype s.ω s.μ continuous_subtype_val s.continuous_char s.cutoff s.continuous s.compact
  have hi : Integrable (fun g => s.cut g • π g x) μ :=
    (hc'.smul (hc x)).integrable_of_hasCompactSupport hf.smul_right
  have hj : Integrable (fun g => s.f g • π g x) μ :=
    (s.continuous.smul (hc x)).integrable_of_hasCompactSupport s.compact.smul_right
  rw [hT.1 x, hA x, ← integral_inner hi, ← integral_inner hj]
  simp only [inner_smul_right]
  rw [s.cut_pairing μ (L := fun g => ⟪y, π g x⟫_ℂ) (continuous_const.inner (hc x)),
    ← integral_mul_const]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  congr 1
  unfold coefficient
  rw [← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun g => ?_)
  rw [mul_left_comm, translate_inner hn hy]

theorem RealizesCut.eq_projection (hT : s.RealizesCut μ π T)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    (hA : ∀ x, A x = ∫ g, s.f g • π g x ∂μ) [(s.centralSpace π).HasOrthogonalProjection] :
    T = (∫ z, s.w z ∂s.μ) • (s.centralSpace π).starProjection.comp A := by
  ext1 x
  rw [smul_apply, ContinuousLinearMap.comp_apply, ← map_smul]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact fun z => hT.2.1 z x
  intro y hy
  rw [inner_eq_zero_symm, inner_sub_right, inner_smul_right, hT.inner hn hc hA x hy, sub_self]

theorem RealizesCut.traceClass (hT : s.RealizesCut μ π T)
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    (hA : ∀ x, A x = ∫ g, s.f g • π g x ∂μ) (ht : IsTraceClass A) : IsTraceClass T := by
  let : CompleteSpace (s.centralSpace π) := (s.isClosed_centralSpace π hn).completeSpace_coe
  rw [hT.eq_projection hn hc hA]
  exact isTraceClass_smul _ _ (isTraceClass_postcomp A _ ht)

end KPTraceCentralTest
end Langlands.KazhdanPatterson
