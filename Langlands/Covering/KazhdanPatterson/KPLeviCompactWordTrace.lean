import Langlands.Covering.KazhdanPatterson.KPLeviCompactOperator
import Langlands.Covering.KazhdanPatterson.KPLeviDiffuseTrace
import Langlands.Covering.KazhdanPatterson.KPSectionWordPair

/-! # Ordered tame insertions into compact test integrals on induced representations -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula RestrictedTensor
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl inl_mul_sectionMap sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
namespace KPTraceCoverData
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "Z" => C.datum.cocycle.Extension
local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace Z := C.datum.adelicTopology
private local instance : IsTopologicalGroup Z := C.datum.adelic_isTopologicalGroup C.levels
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

variable {C} {V : Finset (FinitePlace K)}
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "atV" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)
open private wordIntegral from Langlands.Covering.KazhdanPatterson.KPLabelConvolutionWordProof
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals
open KPSphericalCuspidalFamily Filter
local notation "Letter" => W × Fin (r+2) × Bool
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
variable (hV : C.IsUniformOutside V)
  (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
  (hϖ : ∀ w : {v : FinitePlace K // v ∉ V}, GeneralLinear.Iwasawa.IsUniformizingElement
    (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w))

namespace AdelicUnitaryAction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : C.AdelicUnitaryAction H)

/-- The integrated action of the compact kernel after insertion of a tame word. -/
def compactWordOperator (k : Z → ℂ) (hk : Continuous k) (hK : HasCompactSupport k)
    (l : List Letter) : H →L[ℂ] H :=
  let h := tameWordKernel.spec C V (fun w => (hV w).1) ϖ l hk hK
  π.compactOperator (C.tameWordKernel V (fun w => (hV w).1) ϖ l k) h.1 h.2.1

set_option allowUnsafeReducibility true in
attribute [local irreducible] kpFinitePlaceTwistedCocycle tameSplit

include hϖ in
/-- In an arbitrary adelic unitary action the word acts on the left of the
base integral. The factors are independent of the chosen uniformizers. -/
theorem compactWordOperator_eq (k : Z → ℂ) (hk : Continuous k) (hK : HasCompactSupport k)
    (l : List Letter) : π.compactWordOperator hV ϖ k hk hK l =
    (l.map (π.uniformLetters hV)).prod ∘L π.compactOperator k hk hK := by
  let hv := fun w : W => (hV w).1
  let G := fun w : W => ((σ₀) w).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  let : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (G w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (G w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology ((σ₀) w) (S w)
  let : ∀ w, MeasurableSpace (G w) := fun _ => borel _
  have : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
  let μ : ∀ w, Measure (G w) := fun _ => Measure.haar
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
  let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (S w)
  let hU := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let f := fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w) (ϖ w)
  have hj (w : W) : Continuous (j w) := by
    have he : ⇑(j w) = C.datum.localEmbedding (.inl w.val) ∘ C.traceLocalEquiv w.val :=
      funext (C.traceLocalEquiv_embedding w.val)
    rw [he]
    exact (C.datum.continuous_localEmbedding C.levels _).comp (C.traceLocalHomeomorph w.val (S w)).symm.continuous
  let m := fun s : Letter => μ s.1
  let J := fun s : Letter => ⇑(j s.1)
  let B := fun s : Letter => kpTraceWordTest (m := r) μ U hU f s
  let b := fun s : Letter => ⇑(B s)
  have hJ : ∀ s, Continuous (J s) := fun s => hj s.1
  have hb : ∀ s, Continuous (b s) := fun s => (B s).continuous
  have hB : ∀ s, HasCompactSupport (b s) := fun s => (B s).hasCompactSupport
  have hf : f = fun w : W => kpCoverStandardTest ((σ₀) w) (μ w) (U w) (hU w)
      (kpFiniteUniformizer w.val) := by
    funext w i
    exact kpCoverStandardTest_uniformizer (C.tameSplit_normalized w.val (hv w)) (tameDiagonal C w.val)
      (kpFiniteUniformizer_isUniformizingElement w.val) (hϖ w) (μ w) i
  have hP : ∀ s : Letter, ∀ y, π.uniformLetters hV s y =
      ∫ t, b s t • π.action (J s t) y ∂m s := by
    intro s y
    dsimp only [b,B]
    rw [hf]
    rfl
  apply ContinuousLinearMap.ext
  intro x
  exact (wordIntegral (X := fun s : Letter => G s.1) m J b (coverHaarMeasure cov) π.action x
    (π.continuous x) hJ hb hB hk hK (π.uniformLetters hV) hP l).symm

end AdelicUnitaryAction

open Langlands.Automorphic

/-- A test written as an inverse genuine restricted tensor with the exact
spherical unit at every finite place outside `V`. -/
def HasGenuineUnitTail (C : KPTraceCoverData hζ (r+1) c) (V : Finset (FinitePlace K))
    (k : C.datum.cocycle.Extension → ℂ) : Prop :=
  ∃ u : ∀ i, (C.datum.localCocycle i).Extension → ℂ, C.datum.IsGenuineLocalFactors C.ε.val⁻¹ u ∧
    (∀ w : {v // v ∉ V}, u (.inl w.val) = kpTraceTailUnit C.datum C.ε.val (.inl w.val)) ∧
    C.datum.restrictedTensor u = k

theorem HasGenuineUnitTail.of_wordData
    {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
    {u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ}
    (h : KPSectionWordData C V f u) {k : Z → ℂ} (he : C.datum.restrictedTensor u = k) :
    C.HasGenuineUnitTail V k :=
  ⟨u,h.pair.2.2.2.2.1,fun w => (h.outside w).2,he⟩

variable {k : C.datum.cocycle.Extension → ℂ} (hu : C.HasGenuineUnitTail V k)
    (hk : Continuous k) (hK : HasCompactSupport k)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)

section Single
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : C.AdelicUnitaryAction H} {D : C.LeviSectionFamily}

include hV in
theorem HasGenuineUnitTail.fixed (h : C.HasGenuineUnitTail V k) (π : C.AdelicUnitaryAction H) (x : H) :
    π.compactOperator k hk hK x ∈ fixedSubspace (π.action.comp (C.outsideLift V).subtype) := by
  obtain ⟨u,hg,ht,rfl⟩ := h
  exact π.compactOperator_outside hV hg ht hk hK x

include hϖ hu h1 hr
/-- The scalar word formula for one induced representation. -/
theorem compactWordOperator_trace (hd : π.HasDenseSections hV D) (B : H →L[ℂ] H)
    (hc : IsTraceClass (B ∘L π.compactOperator k hk hK)) (l : List Letter) :
    operatorTrace (B ∘L π.compactWordOperator hV ϖ k hk hK l) =
    operatorTrace (B ∘L π.compactOperator k hk hK) *
      (l.map (heckeLetters (fun v : W => D.parameter v.val))).prod := by
  rw [π.compactWordOperator_eq hV ϖ hϖ]
  exact hd.intertwined h1 hr _ B (hu.fixed hV hk hK π) hc l

/-- A discrete proper inducing family gives one genuine Levi trace term. -/
theorem compactWordOperator_leviTerm [CompactSpace (Global.AdeleQuotient K)]
    (hd : π.HasDenseSections hV D) (hD : D.IsDiscreteProper)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (ht : IsTraceClass (π.compactOperator k hk hK)) (B : H →L[ℂ] H) :
    KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r
      (fun l => operatorTrace (B ∘L π.compactWordOperator hV ϖ k hk hK l)) := by
  have heq : (fun l => operatorTrace (B ∘L π.compactWordOperator hV ϖ k hk hK l)) =
      kpIntertwinedWordTrace (π.compactOperator k hk hK) B (π.uniformLetters hV) := by
    funext l
    rw [π.compactWordOperator_eq hV ϖ hϖ]
    rfl
  rw [heq]
  exact hd.leviTerm h1 hr _ B (hu.fixed hV hk hK π) hD e he ht
end Single

variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)] {H : ∀ i, E i → Type}
  [∀ i x, NormedAddCommGroup (H i x)] [∀ i x, InnerProductSpace ℂ (H i x)]
  [∀ i x, CompleteSpace (H i x)]

include hϖ hu h1 hr in
/-- Countably many interval-twisted induced families give a diffuse sum of
integrated traces. The analytic hypotheses concern only the empty word. -/
theorem compactWordOperator_diffuse (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure]
    (π : ∀ i x, C.AdelicUnitaryAction (H i x)) (D : ∀ i, E i → C.LeviSectionFamily)
    (B : ∀ i x, H i x →L[ℂ] H i x)
    (ht : ∀ i (v : W), IsKPIntervalTwist (fun x => (D i x).parameter v.val))
    (hd : ∀ i, ∀ᵐ x ∂μ i, (π i x).HasDenseSections hV (D i x))
    (hc : ∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L (π i x).compactOperator k hk hK))
    (hi : ∀ i, Integrable (fun x => operatorTrace (B i x ∘L (π i x).compactOperator k hk hK)) (μ i))
    (hb : Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L (π i x).compactOperator k hk hK)‖ ∂μ i)
    (w : W) : KPDiffuseWordExpansion V r w (fun l =>
      ∑' i, ∫ x, operatorTrace (B i x ∘L (π i x).compactWordOperator hV ϖ k hk hK l) ∂μ i) := by
  have heq : (fun l => ∑' i, ∫ x,
      operatorTrace (B i x ∘L (π i x).compactWordOperator hV ϖ k hk hK l) ∂μ i) =
      (fun l => ∑' i, ∫ x, kpIntertwinedWordTrace ((π i x).compactOperator k hk hK) (B i x)
        ((π i x).uniformLetters hV) l ∂μ i) := by
    funext l
    refine tsum_congr fun i => integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [(π i x).compactWordOperator_eq hV ϖ hϖ]
    rfl
  rw [heq]
  exact hV.diffuse h1 hr μ π D (fun i x => (π i x).compactOperator k hk hK) B ht hd
    (fun i => Eventually.of_forall fun x => hu.fixed hV hk hK (π i x)) hc hi hb w

end KPTraceCoverData
end Langlands.KazhdanPatterson
