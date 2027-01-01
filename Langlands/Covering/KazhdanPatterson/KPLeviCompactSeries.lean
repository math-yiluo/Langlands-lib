import Langlands.Covering.KazhdanPatterson.KPLeviCompactWordTrace
import Langlands.Covering.KazhdanPatterson.KPCompressedTraceSeries

/-! # Absolute convergence for discrete series of compact word traces -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

namespace Langlands.KazhdanPatterson
open Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Unramified
open Langlands.Correspondence KPSphericalCuspidalFamily TraceFormula.RestrictedTensor
open scoped Classical _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {V : Finset (FinitePlace K)} {J : Type}
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "Word" => List Letter

/-- Uniform bounds on the supported coordinates propagate summability of the
empty coefficient through arbitrary ordered lists of tests and adjoints. -/
theorem KPBlockWordExpansion.of_summable [CompactSpace (AdeleQuotient K)]
    {R : ∀ (s : ℕ) (U : Finset (FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop}
    (q : J → ℂ) (z : J → W → Eigenvalues (r+1)) (F : J → Word → ℂ)
    (hq : Summable q) (hb : ∀ a : Letter, ∃ M : ℝ, ∀ i, q i ≠ 0 → ‖heckeLetters (z i) a‖ ≤ M)
    (hp : ∀ i, q i ≠ 0 → KPLeviParameter (V := V) R (z i))
    (he : ∀ i l, F i l = q i * (l.map (heckeLetters (z i))).prod) :
    (∀ l, Summable fun i => F i l) ∧ KPBlockWordExpansion R V r (fun l => ∑' i, F i l) := by
  have hs (l : Word) : Summable fun i => q i * (l.map (heckeLetters (z i))).prod := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil, mul_one] using hq
    | cons a l ih =>
      obtain ⟨M,hM⟩ := hb a
      apply (ih.norm.mul_left M).of_norm_bounded
      intro i
      by_cases h : q i = 0
      · simp [h]
      rw [List.map_cons, List.prod_cons, mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM i h) (norm_nonneg _)
  refine ⟨fun l => (hs l).congr fun i => (he i l).symm, J,q,z,?_,?_,hp⟩
  · exact fun w j => hb (w,j,false)
  · intro l
    dsimp only
    rw [tsum_congr (fun i => he i l)]
    exact (hs l).hasSum

namespace KPTraceCoverData
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    (C : KPTraceCoverData hζ (r+1) c)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable {C} (hV : C.IsUniformOutside V)
  (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
  (hϖ : ∀ w : {v : FinitePlace K // v ∉ V}, GeneralLinear.Iwasawa.IsUniformizingElement
    (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w))
  {k : C.datum.cocycle.Extension → ℂ} (hu : C.HasGenuineUnitTail V k)
  (hk : Continuous k) (hK : HasCompactSupport k)
  (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
  (e : ∀ v : FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)

section Family
variable {H : J → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (π : ∀ i, C.AdelicUnitaryAction (H i)) (B : ∀ i, H i →L[ℂ] H i) (a : J → ℂ)

/-- The weighted sum of compact kernel traces, with an additional bounded
operator applied after each test integral. -/
def compactWordSeries (l : Word) : ℂ :=
  ∑' i, a i * operatorTrace (B i ∘L (π i).compactWordOperator hV ϖ k hk hK l)

include hϖ hu h1 hr e he in
/-- Only the weighted empty traces need to be summable. The discrete proper
condition is needed only where such a trace is nonzero. -/
theorem compactWordSeries_expansion [CompactSpace (AdeleQuotient K)]
    (D : J → C.LeviSectionFamily) (hd : ∀ i, (π i).HasDenseSections hV (D i))
    (hp : ∀ i, a i * operatorTrace (B i ∘L (π i).compactOperator k hk hK) ≠ 0 → (D i).IsDiscreteProper)
    (hc : ∀ i, IsTraceClass (B i ∘L (π i).compactOperator k hk hK))
    (hs : Summable fun i => a i * operatorTrace (B i ∘L (π i).compactOperator k hk hK)) :
    (∀ l, Summable fun i => a i * operatorTrace (B i ∘L (π i).compactWordOperator hV ϖ k hk hK l)) ∧
    KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (compactWordSeries hV ϖ hk hK π B a) := by
  refine KPBlockWordExpansion.of_summable _ (fun i v => (D i).parameter v.val) _ hs ?_
    (fun i hi => (hp i hi).leviParameter V h1 e he) ?_
  · intro s
    refine ⟨hV.letterMass s,fun i hi => ?_⟩
    have hne := right_ne_zero_of_mul hi
    exact (norm_le_of_intertwinedTrace_ne_zero _ _ hne
      (fun x => (hd i).fixed h1 hr s (hu.fixed hV hk hK (π i) x))).trans ((π i).uniformLetters_le hV s)
  · intro i l
    rw [compactWordOperator_trace hV ϖ hϖ hu hk hK h1 hr (hd i) (B i) (hc i), mul_assoc]
end Family

include hϖ hu h1 hr e he in
/-- A common trace-class smoothing operator on an orthogonal sum suffices
when the weighted multipliers of its compressions are uniformly bounded. -/
theorem compactWordSeries_of_compression [CompactSpace (AdeleQuotient K)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : J → Submodule ℂ H) [∀ i, CompleteSpace (U i)] (ho : Pairwise fun i j => U i ⟂ U j)
    (π : ∀ i, C.AdelicUnitaryAction (U i)) (B : ∀ i, U i →L[ℂ] U i) (a : J → ℂ)
    (D : J → C.LeviSectionFamily) (hd : ∀ i, (π i).HasDenseSections hV (D i))
    (hp : ∀ i, a i * operatorTrace (B i ∘L (π i).compactOperator k hk hK) ≠ 0 → (D i).IsDiscreteProper)
    (S : H →L[ℂ] H) (hs : IsTraceClass S) (T : ∀ i, U i →L[ℂ] U i)
    (ht : ∀ i, B i ∘L (π i).compactOperator k hk hK = T i ∘L orthogonalCompression (U i) S)
    (M : ℝ) (hm : ∀ i, ‖a i‖ * ‖T i‖ ≤ M) :
    (∀ l, Summable fun i => a i * operatorTrace (B i ∘L (π i).compactWordOperator hV ϖ k hk hK l)) ∧
    KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (compactWordSeries hV ϖ hk hK π B a) := by
  obtain ⟨b,hb,hq⟩ := KPTraceSummable.compression_bounds U ho S hs
  refine compactWordSeries_expansion hV ϖ hϖ hu hk hK h1 hr e he π B a D hd hp ?_ ?_
  · intro i
    rw [ht i]
    exact (operatorTrace_comp_comm (T i) _ (hq i).1).1
  · apply (hb.mul_left M).of_norm_bounded
    intro i
    rw [ht i, norm_mul]
    refine (mul_le_mul_of_nonneg_left ((hq i).2.2 (T i)) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm i) (hq i).2.1

end KPTraceCoverData
end Langlands.KazhdanPatterson
