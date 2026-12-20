import Langlands.Analysis.FourierInductionRows
import Langlands.Analysis.TraceClassHilbertSchmidtProof
import Langlands.Covering.KazhdanPatterson.KPModelCompression

/-! # Fixed-level smoothing from a Fourier model of induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
open MeasureTheory Filter
open scoped ContDiff

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Global Langlands.Global.ArchimedeanGL

variable {Y V F : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (η : Measure Y) (i : Y → V) (σ : Y → F →L[ℂ] F)

/-- Individual smoothing on the inducing fibre. No uniform estimate or
spectral parameter appears in the hypothesis. -/
def IsKPFibreSmoothing : Prop :=
  ∀ g : V → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ B : F →L[ℂ] F, IsHilbertSchmidt B ∧ ∀ w, B w = ∫ z, g (i z) • σ z w ∂η

/-- Trace class for each integrated test implies the fibre hypothesis. -/
theorem IsKPFibreSmoothing.of_traceClass (h : ∀ g : V → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ B : F →L[ℂ] F, IsTraceClass B ∧ ∀ w, B w = ∫ z, g (i z) • σ z w ∂η) :
    IsKPFibreSmoothing η i σ := by
  intro g hg hs
  obtain ⟨B,hB,he⟩ := h g hg hs
  exact ⟨B,isHilbertSchmidt_of_isTraceClass _ hB,he⟩

variable [MeasurableSpace V] [BorelSpace V] (hi : Measurable i)
  (hn : ∀ z w, ‖σ z w‖ = ‖w‖) (hm : ∀ w, AEStronglyMeasurable (fun z => σ z w) η)

include hi hn hm in
/-- A finite-dimensional inducing space requires only local finiteness in
the fibre coordinates. -/
theorem IsKPFibreSmoothing.of_finiteDimensional [FiniteDimensional ℂ F]
    (hfin : ∀ L : Set V, IsCompact L → η (i ⁻¹' L) ≠ ⊤) : IsKPFibreSmoothing η i σ := by
  intro g hg hs
  let L := tsupport g
  let : CompactSpace L := isCompact_iff_compactSpace.mp hs
  have hz (v : V) (hv : v ∉ L) : g v = 0 := by
    by_contra h
    exact hv (subset_tsupport g h)
  refine ⟨_,?_,compactFibreIntegral_apply η i hi (hfin L hs) σ hn hm g hg.continuous hz⟩
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ F
  have : Finite s := b.orthonormal.linearIndependent.finite
  let : Fintype s := Fintype.ofFinite s
  exact ⟨s,b,(hasSum_fintype _).summable⟩

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {E H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopologyEither X F] {D : Type*} [Group D]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
  (π : E → (InfiniteAdelicGL K n) →* (H →L[ℂ] H)) (hπ : ∀ ξ, IsUnitaryRepresentation (π ξ))
  (τ : E → D →* (H →L[ℂ] H)) (U : Subgroup D)
  (ν : Measure X) [IsProbabilityMeasure ν] [SFinite η]
  (C : CompactInductionCoordinates m ν (η.prod (volume : Measure E)))
  (δ : Y × E → ℂ) (J : H →L[ℂ] Lp F 2 ν)

/-- On a total set, the projected orbit has continuous representatives
transforming by the twisted inducing data. -/
def HasKPFourierOrbits : Prop :=
  ∀ ξ, ∃ s : Set H, Dense (Submodule.span ℂ s : Set H) ∧ ∀ z ∈ s,
    ∃ φ : InfiniteAdelicGL K n → C(X,F), Continuous φ ∧
      (∀ g, J (π ξ g (fixedProjection ((τ ξ).comp U.subtype) z)) =
        ContinuousMap.toLp 2 ν ℂ (φ g)) ∧
      C.Covariant (fourierInducingAction δ σ ξ) φ (J z)

include hπ hi hn hm in
/-- Rapid Hilbert–Schmidt estimates for every archimedean test at fixed
level follow from a compact picture with smooth scalar extensions and
individual smoothing on the fibre. -/
theorem IsKPRapidAtLevel.of_fourier {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (R : Lp F 2 ν →L[ℂ] H) (hr : ∀ ξ z, (∀ u : U, τ ξ u z = z) → R (J z) = z)
    (hc : ∀ ξ g (u : U), π ξ g ∘L τ ξ u = τ ξ u ∘L π ξ g)
    (ho : HasKPFourierOrbits η σ m π τ U ν C δ J)
    (he : ∀ a : SmoothCompactKernel K n, Nonempty (SmoothInductionSlice Z C i δ a.val.val))
    (hs : IsKPFibreSmoothing η i σ) : IsKPRapidAtLevel m π hπ τ U := by
  let : SecondCountableTopology (InfiniteAdelicGL K n) := infiniteGL_secondCountableTopology K n
  have hnorm (ξ g) (z : H) : ‖π ξ g z‖ = ‖z‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π ξ g)).mpr ((hπ ξ).2 g) z
  have hmeas (ξ) (z : H) : AEStronglyMeasurable (fun g => π ξ g z) m :=
    ((hπ ξ).1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  refine of_model (V := V) m π hπ τ U ν J R ?_ ?_
  · intro a ξ z
    let w := fixedProjection ((τ ξ).comp U.subtype) z
    have ha := (ArchimedeanGL.continuous K n a.val).integrable_of_hasCompactSupport (μ := m) a.property
    apply hr ξ
    intro u
    change τ ξ u (∫ g, a.val.val g • π ξ g w ∂m) = ∫ g, a.val.val g • π ξ g w ∂m
    rw [← (τ ξ u).integral_comp_comm
      (isometricActionIntegrand_integrable m (π ξ) (hnorm ξ) (hmeas ξ) _ ha w)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    have hw : τ ξ u w = w := fixedProjection_mem ((τ ξ).comp U.subtype) z u
    dsimp only
    rw [map_smul,← ContinuousLinearMap.comp_apply,← hc ξ g u,ContinuousLinearMap.comp_apply,hw]
  · intro a
    obtain ⟨T⟩ := he a
    refine ⟨T.L,T.compactL,T.fibre hi σ hn hm,T.model,?_,?_⟩
    · intro g hg hz
      have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
        (isCompact_iff_compactSpace.mpr T.compactL) (fun v hv => by
          by_contra h
          exact hv (hz v h))
      obtain ⟨B,hB,hb⟩ := hs g hg hgc
      have heq : T.fibre hi σ hn hm ⟨fun v => g v, hg.continuous.comp continuous_subtype_val⟩ = B :=
        ContinuousLinearMap.ext fun w =>
          (compactFibreIntegral_apply η i hi T.finite σ hn hm g hg.continuous hz w).trans (hb w).symm
      rw [heq]
      exact hB
    · intro ξ
      obtain ⟨s,hst,hsz⟩ := ho ξ
      refine ⟨s,hst,fun z hz => ?_⟩
      obtain ⟨φ,hφ,hj,hcov⟩ := hsz z hz
      exact T.integrated_eq hi σ hn hm (π ξ) (hnorm ξ) (hmeas ξ) J ξ
        (fixedProjection ((τ ξ).comp U.subtype) z) (J z) φ hφ hj hcov
        (ArchimedeanGL.continuous K n a.val) a.property

end Langlands.KazhdanPatterson
