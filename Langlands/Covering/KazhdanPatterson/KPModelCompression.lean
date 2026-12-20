import Langlands.Covering.KazhdanPatterson.KPFiniteLevelTraceSummability

/-! # Transferring rapid Hilbert–Schmidt bounds from the compact model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals

variable {E F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Bounds
variable {ι κ : Type*} (b : HilbertBasis ι ℂ F) (d : HilbertBasis κ ℂ H)

private theorem hs_adj (S : F →L[ℂ] H) (hS : IsHilbertSchmidt S) :
    hilbertSchmidtNormIn d S.adjoint = hilbertSchmidtNormIn b S := by
  have ht := hilbertSchmidtProductTrace _ _ _ _ S S.adjoint b d hS (isHilbertSchmidt_adjoint _ hS)
  unfold hilbertSchmidtNormIn
  rw [← traceIn_adjoint_comp_re S.adjoint d,ContinuousLinearMap.adjoint_adjoint,
    ← ht.2.2,traceIn_adjoint_comp_re]

omit [CompleteSpace F] [CompleteSpace H] in
private theorem hs_post {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (S : F →L[ℂ] H) (R : H →L[ℂ] G) (hS : IsHilbertSchmidt S) :
    hilbertSchmidtNormIn b (R ∘L S) ≤ ‖R‖ * hilbertSchmidtNormIn b S := by
  obtain ⟨s,c,hc⟩ := hS
  have h := (hilbertSchmidtBasisIndependence _ _ _ _ S c b).1.mp hc
  have he (i) : ‖(R ∘L S) (b i)‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖S (b i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) _
  have ht := h.mul_left (‖R‖ ^ 2)
  have hn := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) he ht
  have hu := hn.tsum_le_tsum he ht
  rw [tsum_mul_left] at hu
  unfold hilbertSchmidtNormIn
  simpa only [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hu

end Bounds

variable [NormedAddCommGroup E]

/-- Passage from a full compact model to the representation via fixed bounded
maps in both directions, extended linearly over sums of model operators. -/
def kpModelCompression (J : H →L[ℂ] F) (R : F →L[ℂ] H) :
    (E → F →L[ℂ] F) →ₗ[ℂ] (E → H →L[ℂ] H) where
  toFun S x := R ∘L S x ∘L J
  map_add' S T := by ext x z; simp
  map_smul' c S := by ext x z; simp

/-- Uniform rapid decay passes to bounded compressions between different
Hilbert spaces, without a finite-dimensionality hypothesis. -/
theorem kpModelCompression.rapid (J : H →L[ℂ] F) (R : F →L[ℂ] H)
    {S : E → F →L[ℂ] F} (hS : S ∈ kpRapidHilbertSchmidt E F) :
    kpModelCompression J R S ∈ kpRapidHilbertSchmidt E H := by
  refine ⟨continuous_const.clm_comp (hS.1.clm_comp continuous_const), fun d q => ?_⟩
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ F
  obtain ⟨C,hc,hC⟩ := hS.2 b q
  refine ⟨‖R‖ * (‖J.adjoint‖ * C),by positivity,fun x => ?_⟩
  have hs := (hC x).1
  have hj := isHilbertSchmidt_precomp (S x) J hs
  refine ⟨isHilbertSchmidt_postcomp _ R hj,?_⟩
  change hilbertSchmidtNormIn d (R ∘L (S x ∘L J)) ≤ _
  rw [mul_assoc,mul_assoc]
  refine (hs_post d _ R hj).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← hs_adj d b _ hj,ContinuousLinearMap.adjoint_comp]
  refine (hs_post b _ _ (isHilbertSchmidt_adjoint _ hs)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [hs_adj b b _ hs]
  exact (hC x).2

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.RestrictedTensor

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {D : Type*} [Group D] (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
  (π : E → (InfiniteAdelicGL K n) →* (H →L[ℂ] H)) (hπ : ∀ x, IsUnitaryRepresentation (π x))
  (τ : E → D →* (H →L[ℂ] H)) (U : Subgroup D)

/-- To prove smoothing at a given level it suffices to identify the action
on a total set with the rows of a rapidly decreasing compact model kernel.
Only recovery of the output of the smoothed action is required. -/
theorem IsKPRapidAtLevel.of_model {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopologyEither X F] (ν : Measure X) [IsProbabilityMeasure ν]
    (J : H →L[ℂ] Lp F 2 ν) (R : Lp F 2 ν →L[ℂ] H)
    (hrec : ∀ a x z, R (J (kpSmoothedKernel m π hπ
        (fun y => fixedProjection ((τ y).comp U.subtype)) a x z)) =
      kpSmoothedKernel m π hπ (fun y => fixedProjection ((τ y).comp U.subtype)) a x z)
    (hmodel : ∀ a, ∃ (L : Set V) (_ : CompactSpace L) (ρ : C(L,ℂ) →L[ℂ] F →L[ℂ] F)
        (T : SchwartzModelKernel X E L),
      (∀ f : V → ℂ, ∀ hf : ContDiff ℝ ∞ f, (∀ v, v ∉ L → f v = 0) →
        IsHilbertSchmidt (ρ ⟨fun v => f v, hf.continuous.comp continuous_subtype_val⟩)) ∧
      ∀ x, ∃ s : Set H, Dense (Submodule.span ℂ s : Set H) ∧ ∀ z ∈ s, ∀ᵐ k ∂ν,
        J (kpSmoothedKernel m π hπ (fun y => fixedProjection ((τ y).comp U.subtype)) a x z) k =
          ∫ l, T.kernel ρ x (k,l) (J z l) ∂ν) : IsKPRapidAtLevel m π hπ τ U := by
  intro a
  obtain ⟨L,hL,ρ,T,hρ,h⟩ := hmodel a
  suffices he : kpSmoothedKernel m π hπ (fun y => fixedProjection ((τ y).comp U.subtype)) a =
      kpModelCompression J R (T.operator ρ ν) by
    rw [he]
    exact kpModelCompression.rapid J R (kpRapidHilbertSchmidt_of_model ν ρ hρ T)
  funext x
  obtain ⟨s,hs,hz⟩ := h x
  apply ContinuousLinearMap.ext_on hs
  intro z hzs
  refine (hrec a x z).symm.trans (congrArg R ?_)
  apply Lp.ext
  filter_upwards [hz z hzs, continuousOperatorKernel_ae_apply ν (T.kernel ρ x) (J z)] with k hk he
  exact hk.trans he.symm

end Langlands.KazhdanPatterson
