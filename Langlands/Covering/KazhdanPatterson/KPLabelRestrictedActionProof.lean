import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionStatement
import Langlands.Covering.KazhdanPatterson.KPArchTestSquareProof

/-! # From a labelled positive square to a restricted covering operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.Analysis Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor
open NormalizedTwoCocycle.Extension (inl)
open scoped Manifold ContDiff Classical _root_.InnerProductSpace

attribute [local instance] trivialCoefficientAction

section Transport

variable {G : Type} [Group G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (π : G →* (H →L[ℂ] H)) (ρ : G →* (X →L[ℂ] X)) (J : H →L[ℂ] X)
  (hJ : ∀ g x, J (π g x) = ρ g (J x))

include hJ in
private theorem transport_fixed (U : Subgroup G)
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hv : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (x : H) :
    J ((fixedSpace π U).starProjection x) = (fixedSpace ρ U).starProjection (J x) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_fixedSpace.mpr ?_) ?_
  · intro g hg
    rw [← hJ, mem_fixedSpace.mp ((fixedSpace π U).starProjection_apply_mem x) g hg]
  · intro w hw
    have h : J.adjoint w ∈ fixedSpace π U := by
      apply mem_fixedSpace.mpr
      intro g hg
      apply ext_inner_left ℂ
      intro y
      rw [← show ⟪π g⁻¹ y, J.adjoint w⟫_ℂ = ⟪y, π g (J.adjoint w)⟫_ℂ from by
          simpa only [inv_inv] using inner_map_left hu g⁻¹ y (J.adjoint w), ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, hJ, inner_map_left hv, inv_inv,
        mem_fixedSpace.mp hw g hg]
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_inner_eq_zero _ _ h

include hJ in
private theorem transport_finite {S : Type} {D : S → Type} [∀ v, Group (D v)]
    (ι : ∀ v, D v →* G) [∀ v, TopologicalSpace (D v)] [∀ v, SecondCountableTopology (D v)]
    [∀ v, MeasurableSpace (D v)] [∀ v, BorelSpace (D v)]
    (μ : ∀ v, Measure (D v)) [∀ v, (μ v).IsHaarMeasure]
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun a => π (ι v a) x)
    (hn' : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc' : ∀ v x, Continuous fun a => ρ (ι v a) x)
    (f : ∀ v, SchwartzBruhat (D v)) (l : List S) (x : H) :
    J (kpFiniteTests π ι μ hn hc f l x) = kpFiniteTests ρ ι μ hn' hc' f l (J x) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change J (heckeOperator (μ v) π (ι v) hn (hc v) (f v) (kpFiniteTests π ι μ hn hc f l x)) =
      heckeOperator (μ v) ρ (ι v) hn' (hc' v) (f v) (kpFiniteTests ρ ι μ hn' hc' f l (J x))
    rw [← ih, heckeOperator_apply, heckeOperator_apply]
    have hi := isometricActionIntegrand_integrable (μ v) (π.comp (ι v)) (fun g => hn (ι v g))
      (fun y => (hc v y).aestronglyMeasurable) (f v) ((f v).integrable (μ v))
      (kpFiniteTests π ι μ hn hc f l x)
    simp only [MonoidHom.comp_apply] at hi
    rw [← J.integral_comp_comm hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => by
      simp only [map_smul, hJ])

include hJ in
private theorem transport_arch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [MeasurableSpace G] [BorelSpace G]
    (hπ : IsContinuousRepresentation π) (m : Measure G) [IsFiniteMeasureOnCompacts m]
    (b : ManifoldTestFunction 𝓘(ℝ, E) G) (x : H) :
    J (integratedManifoldTestAction 𝓘(ℝ, E) π hπ m b x) = ∫ a, b.val a • ρ a (J x) ∂m := by
  have ho : Continuous (fun a => π a x) := hπ.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun a => b.val a • π a x) m :=
    (b.contMDiff.continuous.smul ho).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right
  rw [integratedManifoldTestAction_apply, ← J.integral_comp_comm hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => by simp only [map_smul, hJ])

omit [CompleteSpace H] [CompleteSpace X] in
private theorem transport_product (P Q R : H →L[ℂ] H) (P' Q' R' : X →L[ℂ] X)
    (hp : ∀ x, J (P x) = P' (J x)) (hq : ∀ x, J (Q x) = Q' (J x))
    (hr : ∀ x, J (R x) = R' (J x)) (p : X →L[ℂ] H) :
    (J ∘L (P ∘L (Q ∘L R))) ∘L p = (P' ∘L (Q' ∘L R')) ∘L (J ∘L p) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, hp, hq, hr]

end Transport

/-- Every vector in a label transforms by the coefficient character. -/
theorem kpLabelAction_inl {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {A : Type} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension} [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
    (ε : A →* ℂˣ) (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ)
    (t : ℝ) (a : A) (x : kpLabelSpace hν ε B d t) :
    kpLabelAction hν ε B d t (inl D.cocycle a) x = (ε a : ℂ) • x := by
  apply Subtype.ext
  have hx := (kpLabelExtension_range hν ε B d t 1 x.val).2 a
  simp only [kpLabelExtension, ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, one_apply_eq_self] at hx
  exact hx

/-- The kernel on the full covering quotient is independent of the selected label. -/
theorem kpLabelRestrictedAction : KPLabelRestrictedActionStatement := by
  intro K _ _ n r _ c hζ C Γ i E _ _ _ _ _ _ _ m _ s
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  obtain ⟨hq, ht, hs, -, -⟩ := kpPureArchimedeanCover K n (r+1) _ C.datum C.levels C.proj
  have : LocallyCompactSpace (InfiniteAdelicGL K (r+1)) :=
    (infiniteAdelicGLRealReductive K (r+1)).locallyCompactSpace
  have : LocallyCompactSpace Γ := hq.locallyCompactSpace
  let b := kpArchTestSquare m i C.ε.val s
  have hb := kpArchTestSquare_spec m i C.ε.val s
  refine ⟨b, hb.1, hb.2.1, ?_⟩
  intro ν hν hfin B d t M R σ hσ G _ j U S D _ ι _ _ _ _ μ _ π ρ hn hc hρ f l L T A F
  let J := M.subtypeL
  have hJ (g : G) (x : M) : J (π g x) = ρ g (J x) := rfl
  have hp := transport_fixed π ρ J hJ U
    (fun g => kpLabelAction_inner hν C.ε.val B d t (j g))
    (fun g x y => (kpL2RightTranslate ν hν (j g)).inner_map_map x y)
  have hf := transport_finite π ρ J hJ ι μ hn hc
    (fun g x => (kpL2RightTranslate ν hν (j g)).norm_map x) hρ f l
  have hsq : integratedManifoldTestAction 𝓘(ℝ, E) σ hσ m b = L.adjoint ∘L L :=
    hb.2.2 σ hσ (fun g => kpLabelAction_inner hν C.ε.val B d t g.val)
      (kpLabelAction_inl hν C.ε.val B d t)
  have ha (x : M) : J ((L.adjoint ∘L L) x) = A (J x) := by
    rw [← hsq]
    exact transport_arch σ (C.pureArchAction hν) J (fun _ _ => rfl) hσ m b x
  exact transport_product J (kpFiniteTests π ι μ hn hc f l) (L.adjoint ∘L L)
    (fixedSpace π U).starProjection F A (fixedSpace ρ U).starProjection hf ha hp
    M.orthogonalProjectionOnto

end Langlands.KazhdanPatterson
