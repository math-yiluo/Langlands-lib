import Langlands.Covering.KazhdanPatterson.KPPositiveSummandTraceStatement
import Langlands.Covering.KazhdanPatterson.KPPositiveOccurrenceTraceProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorProof
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

open Langlands.UnitaryOccurrence Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped ContDiff Manifold

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

private theorem joint_unitary {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (H : G →* (V →L[ℂ] V))
    (hu : ∀ g x, ‖H g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => H g x) :
    IsContinuousRepresentation H := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, x⟩
  change Tendsto (fun p : G × V => H p.1 p.2) (𝓝 (g, x)) (𝓝 (H g x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun p : G × V => ‖p.2 - x‖ + ‖H p.1 x - H g x‖) :=
    (continuous_snd.sub continuous_const).norm.add (((hc x).comp continuous_fst).sub continuous_const).norm
  refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_)
    (show Tendsto (fun p : G × V => ‖p.2 - x‖ + ‖H p.1 x - H g x‖) (𝓝 (g, x)) (𝓝 0) by
      simpa only [sub_self, norm_zero, add_zero] using h.tendsto (g, x))
  simpa only [← map_sub, hu] using norm_sub_le_norm_sub_add_norm_sub (H p.1 p.2) (H p.1 x) (H g x)

-- Every nonzero vector has cyclic span, so some translate survives Z.
private theorem survives_translate {G V : Type} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (R : G →* (V →L[ℂ] V))
    (hi : ∀ N : Submodule ℂ V, IsClosed (N : Set V) →
      (∀ g, ∀ x ∈ N, R g x ∈ N) → N = ⊥ ∨ N = ⊤)
    (Z : V →L[ℂ] V) (hz : Z ≠ 0) (x : V) (hx : x ≠ 0) : ∃ g, Z (R g x) ≠ 0 := by
  let N := ⨅ g, LinearMap.ker (Z ∘L R g).toLinearMap
  have hm (v : V) : v ∈ N ↔ ∀ g, Z (R g v) = 0 := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
  have hclosed : IsClosed (N : Set V) := by
    simp only [N, Submodule.coe_iInf]
    exact isClosed_iInter fun g => (Z ∘L R g).isClosed_ker
  have hs : ∀ a, ∀ v ∈ N, R a v ∈ N := by
    intro a v hv
    refine (hm _).mpr fun g => ?_
    simpa only [map_mul, mul_apply_eq_comp] using (hm v).mp hv (g * a)
  rcases hi N hclosed hs with h | h
  · by_contra! h0
    have := (hm x).mpr h0
    rw [h, Submodule.mem_bot] at this
    exact hx this
  · exfalso
    apply hz
    ext1 v
    simpa using (hm v).mp (by rw [h]; trivial) 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem factor_test {A B G X : Type} [Group A] [Group B] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (R : A →* (X →L[ℂ] X)) (π : B →* (X →L[ℂ] X)) (H : G →* (X →L[ℂ] X))
    (hR : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ g, ∀ x ∈ N, R g x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hgen : ∀ g, ∃ a b, R g = H a * π b) (hcomm : ∀ b g, Commute (π b) (H g))
    (hu : ∀ g x y, ⟪H g x, H g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hc : ∀ x, Continuous fun g => H g x)
    (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W) :
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    let τ := restrictAction H W hW.2.2.1
    (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ IsTopologicallyIrreducible τ ∧
    ∃ (hH : IsContinuousRepresentation H) (hτ : IsContinuousRepresentation τ),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
      [ChartedSpace M G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (t : ManifoldTestFunction J G),
    let L : X →L[ℂ] X := integratedManifoldTestAction (V := X) J H hH μ t
    let Y : W →L[ℂ] W := integratedManifoldTestAction (V := W) J τ hτ μ t
    let P : X →L[ℂ] X := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := X) (F := X) L ∘L L
    let Q : W →L[ℂ] W := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := W) (F := W) Y ∘L Y
    (∀ b, Commute P (π b)) ∧ P ∘L W.subtypeL = W.subtypeL ∘L Q ∧
      ((∃ Z : X →L[ℂ] X, Z ≠ 0 ∧ (∀ g, Commute Z (H g)) ∧ IsTraceClass (E := X) (Z ∘L P)) →
        IsTraceClass (E := W) Q) := by
  intro τ
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  have hn : ∀ g x, ‖H g x‖ = ‖x‖ := fun g x => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hu]
  have ht : ∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ := restrictAction_inner H W hW.2.2.1 hu
  have hi : IsTopologicallyIrreducible τ :=
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hW.1, restrictAction_irreducible H W hW.2.2.1 hW.2.2.2⟩
  have hH := joint_unitary (V := X) H hn hc
  have hτ := joint_unitary (V := W) τ (fun g w => hn g w.val) (fun w => (hc w.val).subtype_mk _)
  refine ⟨ht, hi, hH, hτ, ?_⟩
  intro E _ _ M _ J _ _ _ μ _ t L Y P Q
  have hnz : W.subtypeL ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hW.1
    exact fun h => hx0 (DFunLike.congr_fun h (⟨x, hx⟩ : W))
  obtain ⟨hP, hQ, htrace⟩ := kpPositiveOccurrenceTrace E M J G μ X W H τ hH hτ hu ht hi
    W.subtypeL hnz (fun _ _ => rfl) t
  have hp : ∀ b, Commute P (π b) := fun b => hP _ (hcomm b)
  refine ⟨hp, hQ, ?_⟩
  rintro ⟨Z, hz, hZ, hzp⟩
  apply htrace
  intro x hx
  obtain ⟨g, hg⟩ := survives_translate R hR Z hz x hx
  obtain ⟨a, b, e⟩ := hgen g
  rw [e] at hg
  change Z (H a (π b x)) ≠ 0 at hg
  refine ⟨Z * π b, fun h => (hZ h).mul_left (hcomm b h), ?_, ?_⟩
  · intro h
    apply hg
    have he : Z (H a (π b x)) = H a (Z (π b x)) := DFunLike.congr_fun (hZ a).eq _
    change Z (π b x) = 0 at h
    rw [he, h, map_zero]
  · change IsTraceClass (E := X) (Z * π b * P)
    rw [mul_assoc, ← (hp b).eq, ← mul_assoc]
    exact isTraceClass_precomp (E := X) (Z ∘L P) (π b) hzp

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 3000000 in
/-- A trace-class estimate after one nonzero archimedean intertwiner
suffices for the positive test on each archimedean factor. -/
theorem kpPositiveSummandTrace : KPPositiveSummandTraceStatement := by
  intro K _ _ n r _ A _ _ D σ _ _ hr hA hσ hOpen hπ ν hν _ X hX R B π H W hW G τ
  let := D.adelicTopology
  let : CompleteSpace X := hX.1.completeSpace_coe
  have hu : ∀ g x y, ⟪H g x, H g y⟫_ℂ = ⟪x, y⟫_ℂ := fun g =>
    restrictAction_inner (kpL2RightOperator ν hν) X hX.2.2.1
      (fun a => (kpL2RightTranslate ν hν a).inner_map_map) g.val
  have hc : ∀ x, Continuous fun g => H g x := fun x =>
    ((continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).comp continuous_subtype_val).subtype_mk _
  have hcomm : ∀ b g, Commute (π b) (H g) := fun b g =>
    ((kpCommute_archimedean_finite D g.val (B b) g.property
      (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D b)).map R).symm
  refine factor_test (X := X) R π H
    (restrictAction_irreducible (kpL2RightOperator ν hν) X hX.2.2.1 hX.2.2.2) ?_ hcomm hu hc W hW
  intro g
  obtain ⟨b, rfl⟩ := D.coverMap_surjective g
  refine ⟨⟨_, kpArchPartMem D hr b⟩, b, ?_⟩
  rw [← D.coverMap_restrictIn_mul_restrictIn_compl (kpArchimedeanPlaces K) b, map_mul]
  rfl

end Langlands.KazhdanPatterson
