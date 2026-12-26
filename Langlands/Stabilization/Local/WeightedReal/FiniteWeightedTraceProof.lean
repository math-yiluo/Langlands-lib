import Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTrace

/-! # Finite-rank construction of the twisted weighted trace -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open Langlands.FiniteVectors MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

section Weight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {F : Submodule ℂ V} {W : F →ₗ[ℂ] V} {U : V →L[ℂ] V}

theorem HasFiniteWeightedTrace.unique {a b : ℂ} (ha : HasFiniteWeightedTrace F W U a)
    (hb : HasFiniteWeightedTrace F W U b) : a = b := by
  obtain ⟨L, -, -, rfl, hL⟩ := ha
  obtain ⟨D, -, -, rfl, hD⟩ := hb
  apply congrArg operatorTrace
  ext x
  exact (hL x).choose_spec.trans (hD x).choose_spec.symm

private theorem weight_operator (W : F →ₗ[ℂ] V) (U : V →L[ℂ] V)
    (hU : FiniteDimensional ℂ U.toLinearMap.range ∧ ∀ x, U x ∈ F) :
    ∃ L : V →L[ℂ] V, FiniteDimensional ℂ L.toLinearMap.range ∧ IsTraceClass L ∧
      ∀ x, L x = W ⟨U x, hU.2 x⟩ := by
  have := hU.1
  have hi : U.toLinearMap.range ≤ F := by
    rintro _ ⟨x, rfl⟩
    exact hU.2 x
  let D := (W.comp (Submodule.inclusion hi)).toContinuousLinearMap
  let L := D.comp U.rangeRestrict
  have hL : FiniteDimensional ℂ L.toLinearMap.range := by
    apply Submodule.finiteDimensional_of_le (S₂ := D.toLinearMap.range)
    rintro _ ⟨x, rfl⟩
    exact ⟨U.rangeRestrict x, rfl⟩
  exact ⟨L, hL, isTraceClass_of_finiteDimensional_range L hL, fun _ => rfl⟩

private theorem trace_form {T : Type*} [AddCommGroup T] [Module ℂ T]
    (U : T →ₗ[ℂ] (V →L[ℂ] V))
    (hU : ∀ f, FiniteDimensional ℂ (U f).toLinearMap.range ∧ ∀ x, U f x ∈ F)
    (W : F →ₗ[ℂ] V) :
    ∃ J : T →ₗ[ℂ] ℂ, ∀ f, HasFiniteWeightedTrace F W (U f) (J f) := by
  choose L hfin htr hL using fun f => weight_operator W (U f) (hU f)
  have hadd (f g : T) : L (f + g) = L f + L g := by
    ext x
    rw [add_apply, hL, hL, hL, ← map_add]
    apply congrArg W
    apply Subtype.ext
    exact congrArg (fun A : V →L[ℂ] V => A x) (map_add U f g)
  have hsmul (c : ℂ) (f : T) : L (c • f) = c • L f := by
    ext x
    rw [smul_apply, hL, hL, ← map_smul]
    apply congrArg W
    apply Subtype.ext
    exact congrArg (fun A : V →L[ℂ] V => A x) (map_smul U c f)
  let J : T →ₗ[ℂ] ℂ :=
    { toFun := fun f => operatorTrace (L f)
      map_add' := fun f g => by rw [hadd, operatorTrace_add _ _ (htr f) (htr g)]
      map_smul' := fun c f => by rw [hsmul, operatorTrace_smul _ _ (htr f)]; rfl }
  exact ⟨J, fun f => ⟨L f, hfin f, htr f, rfl, fun x => ⟨_, hL f x⟩⟩⟩

end Weight

private def integrate_twist {T V : Type*} [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (I : T →ₗ[ℂ] (V →L[ℂ] V)) (B : V →L[ℂ] V) : T →ₗ[ℂ] (V →L[ℂ] V) where
  toFun f := (I f).comp B
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

section Integration

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type u} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

local notation "Test" => ManifoldTestFunction 𝓘(ℝ, E) G

private theorem finite_range (V : HilbertRepresentation G) (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) (hadm : IsAdmissibleLC V.action K) (B : V.Space →L[ℂ] V.Space)
    (f : Test) (hf : f ∈ compactFiniteTests E (fun (k : K) (g : G) => (k : G)⁻¹ * g)) :
    let U := (integratedManifoldTestAction 𝓘(ℝ, E) V.action V.continuous_action μ f).comp B
    FiniteDimensional ℂ U.toLinearMap.range ∧
      ∀ x, U x ∈ kFiniteVectors V.toFrechet.linearRepresentation K := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let S := leftTranslateSpan K f.val
  obtain ⟨D, hD, h⟩ := hf
  have : FiniteDimensional ℂ D := (Submodule.fg_iff_finiteDimensional _).mp hD
  have : FiniteDimensional ℂ S := by
    apply Submodule.finiteDimensional_of_le (S₂ := D)
    exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact h k)
  have hs : S ≤ manifoldTestFunctions 𝓘(ℝ, E) G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (leftTranslateManifoldTest 𝓘(ℝ, E) (k : G) f).property
  let j := Submodule.inclusion hs
  let I := integratedManifoldTestAction 𝓘(ℝ, E) V.action V.continuous_action μ
  let e : S →ₗ[ℂ] (V.Space → V.Space) :=
    { toFun := fun φ x => I (j φ) (B x)
      map_add' := fun φ ψ => by funext x; simp
      map_smul' := fun c φ => by funext x; simp }
  let σ := leftTranslateRep K f.val
  let ρ : Representation ℂ K V.Space := V.toFrechet.linearRepresentation.comp K.subtype
  have he (k : K) (φ : S) (x : V.Space) : e (σ k φ) x = ρ k (e φ x) := by
    change I (leftTranslateManifoldTest 𝓘(ℝ, E) (k : G) (j φ)) (B x) = _
    unfold I
    rw [integratedManifoldTestAction_leftTranslate]
    rfl
  let w : S := ⟨f.val, Submodule.subset_span ⟨1, by simp⟩⟩
  have hw : IsFiniteVector σ w := by
    unfold IsFiniteVector
    infer_instance
  have hspan := finiteDimensional_span_range_of_compactCoordinates σ ρ hadm
    (continuous_leftTranslateRep K f.contMDiff.continuous f.hasCompactSupport
      ((Submodule.fg_iff_finiteDimensional S).mpr inferInstance)) e he w hw
  constructor
  · apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range (e w)))
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
  · intro x
    let ev : σ.IntertwiningMap ρ :=
      { toLinearMap := (LinearMap.proj x).comp e
        isIntertwining' := fun k => LinearMap.ext fun φ => he k φ x }
    exact hw.map ev

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem compare_trace {X : Type v} {B : TwistedSpace G X} {χ : G →* ℂ}
    (π : OmegaRepresentation.{u,v,w} B χ) (δ : X) (μ : Measure G) [μ.IsHaarMeasure]
    (F : Submodule ℂ π.ordinary.Space) (φ : X → ℂ) (f : Test)
    (hφ : ∀ g, φ (B.left g δ) = f.val g) (c : ℂ)
    (hc : HasFiniteWeightedTrace F F.subtype
      ((integratedManifoldTestAction 𝓘(ℝ, E) π.ordinary.action π.ordinary.continuous_action μ f).comp
        (π.op δ)) c) : π.HasTrace δ μ φ c := by
  obtain ⟨L, -, hL, rfl, he⟩ := hc
  refine ⟨L, hL, rfl, fun x => ?_⟩
  let t (g : G) := f.val g • π.ordinary.action g (π.op δ x)
  have hint : Integrable t μ := by
    have h := π.ordinary.continuous_action.comp (continuous_id.prodMk (continuous_const
      (y := π.op δ x)))
    exact (f.contMDiff.continuous.smul h).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  let i := (Subtype.val : (⊤ : Subgroup G) → G)
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe (s := ((⊤ : Subgroup G) : Set G)) (by simp)
  have hm : (μ.comap i).map i = μ := by
    rw [hi.map_comap]
    simp [i]
  simp_rw [hφ]
  constructor
  · change Integrable (t ∘ i) (μ.comap i)
    rw [← hi.integrable_map_iff, hm]
    exact hint
  · rw [(he x).choose_spec]
    change (∫ g, t g ∂μ) = ∫ h, t (i h) ∂μ.comap i
    rw [← hi.integral_map, hm]

end Integration

set_option maxHeartbeats 400000 in
theorem finiteWeightedTrace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type u) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    (X : Type v) : FiniteWeightedTraceStatement.{u,v,w} E G X := by
  intro B χ π δ μ _ K hadm T F U
  let I := integratedManifoldTestAction 𝓘(ℝ, E) π.ordinary.action π.ordinary.continuous_action μ
  let U' := integrate_twist (T := ↥T) (V := π.ordinary.Space) (I.comp T.subtype) (π.op δ)
  have hU (f : T) : FiniteDimensional ℂ (U f).toLinearMap.range ∧ ∀ x, U f x ∈ F :=
    finite_range E π.ordinary μ K hadm (π.op δ) f.val f.property
  refine ⟨hU, fun W => ?_⟩
  obtain ⟨J, hJ⟩ := trace_form (T := ↥T) (V := π.ordinary.Space) (F := F) U' hU W
  refine ⟨J, ⟨hJ, ?_⟩, ?_⟩
  · intro hW φ f hφ
    have hh := hJ f
    rw [hW] at hh
    exact compare_trace E π δ μ F φ f.val hφ (J f) hh
  · intro J' hJ'
    exact LinearMap.ext fun f => (hJ'.1 f).unique (hJ f)

end Langlands.Stabilization.Local.WeightedReal
