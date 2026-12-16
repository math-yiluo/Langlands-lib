import Langlands.Representation.RealReductive.IntermediateSubgroupCharacter

/-! # Support of characters induced from an open normal subgroup of finite index -/

noncomputable section
open Function Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory Set
open scoped Classical Langlands.RealReductive
set_option autoImplicit false
namespace Langlands.RealReductive

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)]
  (π : U →* (E →L[ℂ] E))

local notation "ρ" => finiteIndexInducedAction U π
local notation "i₀" => finiteIndexInducedIdentityInclusion U π
local notation "p₀" => Subtype.val (finiteIndexInducedIdentityEvaluation U π)

omit [CompleteSpace E] in
private theorem finiteIndex_zero_entry {g : G} (hg : g ∉ U) (x : E) :
    p₀ (ρ g (i₀ x)) = 0 := by
  have hn : QuotientGroup.mk' U g ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
  change π (finiteIndexIdentityRepresentative U)⁻¹ (ρ g (i₀ x) (1 : G ⧸ U)) = 0
  rw [finiteIndexInducedAction_apply, one_mul, finiteIndexInducedIdentityInclusion_apply,
    ite_eq_right hn, map_zero, map_zero]

/-- A Hilbert action is realized isometrically as induction of `π` from `U`. -/
def HasFiniteIndexModel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (σ : G →* (V →L[ℂ] V)) : Prop :=
  ∃ L : V ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => E),
    ∀ (g : G) v, L (σ g v) = ρ g (L v)

variable [TopologicalSpace G]

set_option maxHeartbeats 900000 in
/-- A test vanishing throughout the inducing subgroup has zero trace in the induced model. -/
theorem HasFiniteIndexModel.trace_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {σ : G →* (V →L[ℂ] V)} (hσ : HasFiniteIndexModel U π σ)
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c : ℂ}
    (hT : HasTraceOn σ H μ f c) (hf : ∀ g ∈ U, f g = 0) : c = 0 := by
  obtain ⟨L,hL⟩ := hσ
  obtain ⟨T,hT,htr,hi⟩ := HasTraceOn.of_linearIsometryEquiv (π' := ρ) L hL hT
  rw [← htr, ← conjugateCompressionTraceSum_finiteIndexInducedAction U π Quotient.out
    (fun q => QuotientGroup.out_eq' q) T hT, conjugateCompressionTraceSum, finsum_eq_sum_of_fintype]
  apply Finset.sum_eq_zero
  intro q _
  suffices hz : conjugateCompressionAlong ρ i₀ p₀ T q.out = 0 by rw [hz, operatorTrace_zero]
  let g := q.out
  let B := (p₀).comp (ρ g⁻¹)
  ext x
  let y := ρ g (i₀ x)
  change B (T y) = 0
  rw [(hi y).2, ← B.integral_comp_comm (hi y).1]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  change B (f (z : G) • ρ (z : G) y) = 0
  by_cases hu : (z : G) ∈ U
  · rw [hf _ hu, zero_smul, map_zero]
  have hn : g⁻¹ * (z : G) * g ∉ U := by
    intro h
    apply hu
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
      (inferInstance : U.Normal).conj_mem _ h g
  have he : B (ρ (z : G) y) = 0 := by
    change p₀ (ρ g⁻¹ (ρ (z : G) (ρ g (i₀ x)))) = 0
    simpa only [map_mul, mul_apply_eq_comp] using finiteIndex_zero_entry U π hn x
  rw [map_smul, he, smul_zero]

namespace RealReductiveGroup

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

set_option maxHeartbeats 1200000 in
/-- The regular character of the induced model vanishes outside the inducing subgroup. -/
theorem regularCharacter_eq_zero_off_finiteIndexModel
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {δ : HilbertRepresentation.{v,w} G} {χ : R.splitComponent →* ℂˣ}
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ) (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)]
    (ho : IsOpen (U : Set G)) (π : U →* (E →L[ℂ] E)) (hm : HasFiniteIndexModel U π δ.action)
    {x : G} (hx : R.IsRegular x) (hn : x ∉ U) : Θ ((R.fullSliceEquiv h₀).symm x) = 0 := by
  let W := R.regularSet ∩ (U : Set G)ᶜ
  have hW : IsOpen W := R.isOpen_regularSet.inter (U.isClosed_of_isOpen ho).isOpen_compl
  let Φ := Θ ∘ (R.fullSliceEquiv h₀).symm
  have hc : ContinuousOn Φ W := hΘ.1.comp (R.fullSliceEquiv h₀).symm.continuous.continuousOn
    (fun _ h => h.1)
  refine (R.eqOn_of_fullSlice_test_integrals (μ := μ) (χ := χ) (b := fun _ => 0)
    h₀ hs hW hc continuousOn_const ?_) (show x ∈ W from ⟨hx, hn⟩)
  intro f hf
  have hfu (g : G) (hg : g ∈ U) : f.val g = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hf h).2 hg)
  have hΦ (g : R.zeroGroup) : Φ (g : G) = Θ g :=
    congrArg Θ ((R.fullSliceEquiv h₀).symm_apply_apply g)
  simp only [hΦ, mul_zero, integral_zero]
  exact ⟨hΘ.2.1 _ f.2, integrable_zero _ _ _, HasFiniteIndexModel.trace_zero U π hm (hΘ.2.2 _ f.2) hfu⟩

end RealReductiveGroup
end Langlands.RealReductive
