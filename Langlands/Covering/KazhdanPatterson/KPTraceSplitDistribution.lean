import Langlands.Covering.KazhdanPatterson.KPTraceOperatorDistribution
import Langlands.Covering.KazhdanPatterson.KPTraceWordIntegral

/-! # Local invariant distributions after split and central integration -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution

/-- A family of continuous compactly supported functions indexed linearly by
local tests, with local conjugations induced by conjugations of the ambient group. -/
def KPTraceEquivariantFamily {X Y : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y] (F : SchwartzBruhat X → Y → ℂ) : Prop :=
  (∀ f k y, F (f + k) y = F f y + F k y) ∧
  (∀ (d : ℂ) f y, F (d • f) y = d * F f y) ∧
  (∀ f, Continuous (F f) ∧ HasCompactSupport (F f)) ∧
  (∀ a : X, ∃ b : Y, ∀ f y, F (Hecke.TestFunction.pullback (conjugationHomeomorph a) f) y =
    F f (b * y * b⁻¹))

section Split
variable {X Y P M : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [Group Y] [TopologicalSpace Y] [CommGroup P] [TopologicalSpace P] [T2Space P] [MeasurableSpace P]
  [BorelSpace P] [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
  (e : Y ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] (c : ℂ)
  (ρ : Measure (Subgroup.center M)) [IsFiniteMeasureOnCompacts ρ]
  {ψ : Subgroup.center M →* ℂˣ} {w : Subgroup.center M → ℂ} {Λ : Subgroup (Subgroup.center M)}
  {F : SchwartzBruhat X → Y → ℂ}

omit [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)] in
private theorem split_int {k : Y → ℂ} (hc : Continuous k) (hk : HasCompactSupport k) (m : M) :
    Integrable (fun p => c⁻¹ * k (e.symm (p,m))) α := by
  have hs : HasCompactSupport (fun p => k (e.symm (p,m))) := by
    apply HasCompactSupport.intro ((hk.isCompact.image e.continuous).image continuous_fst)
    intro p hp
    exact image_eq_zero_of_notMem_tsupport (show e.symm (p,m) ∉ tsupport k from
      fun h => hp ⟨(p,m),⟨_,h,e.apply_symm_apply _⟩,rfl⟩)
  exact ((hc.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    hs).const_mul _

set_option maxHeartbeats 600000 in
theorem KPTraceEquivariantFamily.splitCut (h : KPTraceEquivariantFamily F)
    (hψ : Continuous ψ) (hw : kpTraceCutoff Λ w) :
    KPTraceEquivariantFamily (fun f => kpTraceSplitCut e α c ρ ψ w (F f)) := by
  let S := fun f => kpTraceNormalizedSplit e α c (F f)
  have hs (f) := kpTraceNormalizedSplit_test e α c (h.2.2.1 f).1 (h.2.2.1 f).2
  have hi (f) (m : M) : Integrable (fun z : Subgroup.center M =>
      w z * (S f (z.val * m) * (ψ z : ℂ))) ρ := by
    have hc : Continuous fun z : Subgroup.center M => S f (z.val * m) * (ψ z : ℂ) :=
      ((hs f).1.comp (continuous_subtype_val.mul continuous_const)).mul (Units.continuous_val.comp hψ)
    exact (hw.1.mul hc).integrable_of_hasCompactSupport hw.2.1.mul_right
  refine ⟨?_,?_,fun f => kpTraceCutoffAverage_compact Λ _ _ _ continuous_subtype_val hψ hw
    (hs f).1 (hs f).2,?_⟩
  · intro f k m
    have he (x) : S (f+k) x = S f x + S k x := by
      simp only [S,kpTraceNormalizedSplit,kpTraceSplitAverage,h.1,mul_add]
      exact integral_add (split_int e α c (h.2.2.1 f).1 (h.2.2.1 f).2 x)
        (split_int e α c (h.2.2.1 k).1 (h.2.2.1 k).2 x)
    unfold kpTraceSplitCut kpTraceCutoffAverage
    simp only [show kpTraceNormalizedSplit e α c (F (f + k)) = S f + S k from funext he,
      Pi.add_apply, add_mul, mul_add]
    exact integral_add (hi f m) (hi k m)
  · intro d f m
    have he (x) : S (d • f) x = d * S f x := by
      simp only [S,kpTraceNormalizedSplit,kpTraceSplitAverage,h.2.1,mul_left_comm c⁻¹ d]
      exact integral_const_mul _ _
    unfold kpTraceSplitCut kpTraceCutoffAverage
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    change w z * (S (d • f) _ * _) = d * (w z * (S f _ * _))
    rw [he]
    ring
  · intro a
    obtain ⟨b,hb⟩ := h.2.2.2 a
    refine ⟨(e b).2,fun f m => ?_⟩
    unfold kpTraceSplitCut kpTraceCutoffAverage
    apply integral_congr_ae
    filter_upwards with z
    congr 2
    unfold kpTraceNormalizedSplit kpTraceSplitAverage
    apply integral_congr_ae
    filter_upwards with p
    rw [hb]
    congr 2
    apply e.injective
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply,e.apply_symm_apply]
    apply Prod.ext
    · change (e b).1 * p * (e b).1⁻¹ = p
      rw [mul_comm (e b).1 p, mul_assoc, mul_inv_cancel, mul_one]
    · simp only [Prod.snd_mul, Prod.snd_inv, Subgroup.subtype_apply, ← mul_assoc,
        (Subgroup.mem_center_iff.mp z.property (e b).2)]

end Split

/-- Any trace relation for all local tests after split and cutoff averaging
is given by an invariant distribution on the original local test space. -/
def KPTraceSplitDistributionStatement : Prop :=
  ∀ {X Y P M : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y] [CommGroup P] [TopologicalSpace P] [T2Space P] [MeasurableSpace P]
    [BorelSpace P] [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace (Subgroup.center M)] [BorelSpace (Subgroup.center M)]
    (e : Y ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] (c : ℂ)
    (ρ : Measure (Subgroup.center M)) [IsFiniteMeasureOnCompacts ρ]
    {ψ : Subgroup.center M →* ℂˣ} {w : Subgroup.center M → ℂ} {Λ : Subgroup (Subgroup.center M)}
    (Γ : Subgroup M) [DiscreteTopology Γ] (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {F : SchwartzBruhat X → Y → ℂ}, KPTraceEquivariantFamily F → Continuous ψ → kpTraceCutoff Λ w →
    (∀ f, ∃ z, kpTraceOperatorTrace Γ μ (kpTraceSplitCut e α c ρ ψ w (F f)) z) →
    ∃ T : Distribution X, T.IsConjugationInvariant ∧
      ∀ f z, kpTraceOperatorTrace Γ μ (kpTraceSplitCut e α c ρ ψ w (F f)) z ↔ T f = z

theorem kpTraceSplitDistribution : KPTraceSplitDistributionStatement := by
  intro X Y P M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e α _ c ρ _ ψ w Λ Γ _ μ _ _ F h hψ hw ht
  have he := h.splitCut e α c ρ hψ hw
  let L : SchwartzBruhat X →ₗ[ℂ] (M → ℂ) := {
    toFun := fun f => kpTraceSplitCut e α c ρ ψ w (F f)
    map_add' := fun f k => funext (he.1 f k)
    map_smul' := fun d f => funext (he.2.1 d f) }
  exact kpTraceOperatorDistribution Γ μ L he.2.2.1 he.2.2.2 ht

end Langlands.KazhdanPatterson
