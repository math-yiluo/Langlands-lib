import Langlands.Covering.KazhdanPatterson.KPOrbitalWordComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
import Langlands.Covering.KazhdanPatterson.KPBlockWordExpansion

/-! # Block comparison with separate tests at the infinite places -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

open Langlands.TraceFormula Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Automorphic.OperatorDeterminantSlice
open GeneralLinearLocalChart
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K p).Completion

private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
open Langlands.TraceFormula.ArchimedeanUnitary
attribute [local instance] kpLinearFactorsCuspidalComplete
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace
    (PlaceGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of K)) (.inr p)) := GeneralLinearLocalChart.totallyDisconnectedSpace K r p

private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

open Langlands.Analysis
open GeneralLinear.Iwasawa (IsUniformizingElement)
open HarmonicAnalysis.Distribution (IsAntiGenuine)
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal _root_.InnerProductSpace

local notation "Arch" => InfiniteAdelicGL K (r+1)
local notation "Test" => SmoothCompactKernel K (r+1)

def KPRealizedArchTrace (χ : Test → ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (σ : Arch →* (H →L[ℂ] H)) (A : Test → (H →L[ℂ] H)),
    IsIrreducibleUnitaryRepresentation σ ∧
    (∀ g, IsIntegratedOperator (leftHaarMeasure K (r+1)) σ g (A g)) ∧
      ∀ g, operatorTrace (A g) = χ g

omit [CompactSpace (AdeleQuotient K)] in
private theorem joinTrace {I X : Type} (χ : I → Test → ℂ) (hχ : ∀ i, KPRealizedArchTrace (χ i))
    (Y : X → Type) [∀ x, NormedAddCommGroup (Y x)] [∀ x, InnerProductSpace ℂ (Y x)]
    [∀ x, CompleteSpace (Y x)]
    (τ : ∀ x, Arch →* (Y x →L[ℂ] Y x)) (Z : ∀ x, Test → (Y x →L[ℂ] Y x))
    (hirr : ∀ x, IsIrreducibleUnitaryRepresentation (τ x))
    (hint : ∀ x g, IsIntegratedOperator (leftHaarMeasure K (r+1)) (τ x) g (Z x g)) :
    ∃ (H : I ⊕ X → Type) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (σ : ∀ k, Arch →* (H k →L[ℂ] H k)) (A : ∀ k, Test → (H k →L[ℂ] H k)),
      (∀ k, IsIrreducibleUnitaryRepresentation (σ k)) ∧
      (∀ k g, IsIntegratedOperator (leftHaarMeasure K (r+1)) (σ k) g (A k g)) ∧
      (∀ i g, operatorTrace (A (.inl i) g) = χ i g) ∧
      (∀ x g, operatorTrace (A (.inr x) g) = operatorTrace (Z x g)) := by
  let φ := Sum.elim χ (fun x g => operatorTrace (Z x g))
  have hφ : ∀ k, KPRealizedArchTrace (φ k) := by
    rintro (i|x)
    · exact hχ i
    · exact ⟨Y x, inferInstance, inferInstance, inferInstance, τ x, Z x, hirr x, hint x, fun _ => rfl⟩
  unfold KPRealizedArchTrace at hφ
  choose H a b u σ A h using hφ
  exact ⟨H,a,b,u,σ,A,fun k => (h k).1,fun k => (h k).2.1,fun i => (h (.inl i)).2.2,
    fun x => (h (.inr x)).2.2⟩

/-- Fixed central labels and a trace identity up to lower rank contributions,
allowing a separate linear kernel at infinity for each test. -/
def KPTransferredBlockComparisonStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (hr : 0 < r) (c : ℤ)
    (h1 : KPMezoAssumptionOne n (r + 1) c) (C : KPTraceCoverData hζ (r+1) c)
    (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
    (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm),
    (∀ p (x : K), e p (algebraMap K (FiniteCompletion K p) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K p).Completion x) →
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 →
    ∀ [IsFiniteMeasure ν],
  ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
  ∀ (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : {v // v ∉ V}, IsUniformizingElement
      (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
  let σ := fun p : V => kpFinitePlaceTwistedCocycle hζ p.val c C.hc C.ρ
  let G := fun p : V => (σ p).Extension
  ∀ D : ∀ p, LocalSplitData (projection (σ p)),
  (∀ p : V, @IsHomeomorph _ _ _ (D p).topology
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ p.val c C.hc C.ρ C.hJ C.s C.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ p.val c C.hc C.ρ).symm)) →
  letI : ∀ p, TopologicalSpace (G p) := fun p => (D p).topology
  letI : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  ∀ (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure] (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
  let m := leftHaarMeasure K (r+1)
  let I := KPSphericalCuspidalFamily n r e V
  ∃ (d : KPLinearIndex K r → ℝ) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ)
    (χ : I → SmoothCompactKernel K (r+1) → ℂ),
    C.TraceCentralLabels ν hν B δ ∧ (∀ i, KPRealizedArchTrace (χ i)) ∧ ∀ t : ℝ,
    ∀ ft : ∀ p, SchwartzBruhat (G p), (∀ p, IsAntiGenuine (inl (σ p))
      (kpFinitePlaceCoefficientCharacter hζ p.val C.ε.val C.ε.property).val (ft p)) →
    ∀ (a : V → ℝ≥0) (f : ∀ p : V, SchwartzBruhat (M p.val)),
    (∀ p, (μ p).map (projection (σ p)) = a p • kpLinearCompletionHaar e he r p.val ∧
      KPLinearOrbitalMatch (D p) (f p) (ft p)) →
    ∀ g : SmoothCompactKernel K (r+1),
    let T := C.traceTest hr h1 V D m ν hν B δ t μ ft g
    ∃ (g' : SmoothCompactKernel K (r+1)) (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)),
      ({v // v ∉ U} → Eigenvalues (s+1)) → Prop),
      (∀ i : I, d i.linearIndex = t → operatorTrace (kpLinearInfiniteOperator i.linearIndex g') = χ i g) ∧
      KPBlockTraceInduction R ∧
      KPBlockWordExpansion R V r (fun l => kpOrbitalWordScale V n a r *
        kpLinearRestrictedWordTrace V g' (kpLinearCompletionTests e he V f) d t l -
        operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

set_option Elab.async false in
theorem kpWordTraceComparison_of_transferredBlocks
    (h : KPTransferredBlockComparisonStatement) : KPWordTraceComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c h1 hc ρ J hJ s hs hcoeff hTor top group hOpen hproj ε hε e he heK
    ν hν hne hfin
  let C : KPTraceCoverData hζ (r+1) c :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, group, hOpen, hproj, ⟨ε,hε⟩⟩
  obtain ⟨V₁,hV₁⟩ := h K n hζ r hr c h1 C e he heK ν hν hne
  obtain ⟨V₂,hV₂⟩ := exists_kpTameOutside K n r
  refine ⟨V₁ ∪ V₂, ?_⟩
  intro V hV G D hD μ hμ B hB ho hd I X cls L
  obtain ⟨hv,ϖ,hϖ,hgen⟩ := hV₂ V (Finset.Subset.trans Finset.subset_union_right hV)
  obtain ⟨d,δ,χ,hδ,hχ,ht⟩ := hV₁ V (Finset.Subset.trans Finset.subset_union_left hV) hv ϖ hϖ D hD μ B hB ho hd
  let m := leftHaarMeasure K (r+1)
  obtain ⟨Y, _, _, _, τ, Z, hirr, hint, hw⟩ := C.exists_traceWeightFamily hr h1 V D m e hv he ϖ hϖ hν hB ho
  obtain ⟨H, a,b,u, σ,R, hσ,hR,hL,hX⟩ := joinTrace χ hχ Y τ Z hirr hint
  refine ⟨ArchimedeanGL.borelMeasurableSpace K (r+1),
    ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1), m, inferInstance,
    H,a,b,u,σ,R,hσ,hR,kpJoinedLabels (n := n) e V d δ, ?_⟩
  intro t ft ha g
  obtain ⟨u,hu⟩ := C.traceTest_spectrum V hv ϖ e hr h1 D m he hϖ hgen ν hν B δ t μ ft g hB ho hd
    (C.traceLevelSmoothing_of_centralLabels hr h1 V D m hv ν hν B δ hne hδ t)
  obtain ⟨s₀, f, hf, _, hwf⟩ := kpLinearOrbitalWeight e he C.hcoeff V D ε hε hr h1 hv μ ft ha
  obtain ⟨g',P,hg',hi,hp⟩ := ht t ft ha s₀ f hf g
  obtain ⟨T,q,z,hc⟩ := KPSphericalCuspidalFamily.CoverWordSpectrum.compare_orbital V g' e he f d t hr h1 hv s₀ hu
    (hp.proper hi)
  refine ⟨_,_,T,q,z,hc,?_,?_⟩
  · intro i x hl M₀ _ _ π hπ hi
    rw [hX x g]
    exact hw i x hl δ t μ ft g M₀ π hπ hi
  · intro i W _ _ π U _ _ τ h htau
    refine (hwf g' d t i W π U τ h htau).trans ?_
    change (if d i.linearIndex = t then _ else 0) * _ =
      (if d i.linearIndex = t then _ else 0) * _
    rw [hL i g]
    by_cases hi : d i.linearIndex = t
    · exact congrArg (_ * ·) (hg' i hi)
    · simp only [ite_eq_right hi, zero_mul]

/-- Separating the proper terms recovers the simultaneous expansion. -/
theorem kpInvariantSpectralExpansion_of_transferredBlocks
    (h : KPTransferredBlockComparisonStatement) : KPInvariantSpectralExpansionStatement :=
  kpInvariantSpectralExpansion_of_wordTraceComparison (kpWordTraceComparison_of_transferredBlocks h)

end Langlands.KazhdanPatterson
