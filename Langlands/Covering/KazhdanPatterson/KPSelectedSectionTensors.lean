import Langlands.Covering.KazhdanPatterson.KPSectionWordPair
import Langlands.Covering.KazhdanPatterson.KPSelectedAdelicKernel
import Langlands.Covering.KazhdanPatterson.KPArchAdelicTensors
import Langlands.Covering.KazhdanPatterson.KPTraceLinearDistribution
import Langlands.Covering.KazhdanPatterson.KPLinearOrbitalWeight

/-! # Assembling the tensors for the selected trace kernels -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open HarmonicAnalysis ArchimedeanGL GeneralLinearGroupPoints KPArchRadial
open kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (inl projection)
open Filter Automorphic CompletionPadic
open scoped Classical _root_.CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
local notation "D" => C.datum
local notation "Place" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "B" => fun w => ((D).localCocycle w).Extension
local notation "I" => NumberField.InfinitePlace K
local notation "G∞" => InfiniteAdelicGL K (r+1)
local notation "P" => FinitePlace K
local notation "M" => fun v : P => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "E" => adelicHomeomorph K (r+1)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
private local instance (v : FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r v
private local instance (w : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle w).Extension := C.topology w
private local instance (w : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle w).Extension := C.group w
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

/-- The section used in the trace, valued in the purely archimedean subgroup. -/
def traceArchLift (x : G∞) : kpPureArchimedeanSubgroup D :=
  ⟨C.traceInfiniteMap hr h1 x, by
    change AdelicGL.finite K (r+1) (kpNumberFieldAdelicProjection D (C.traceInfiniteMap hr h1 x)) = 1
    rw [C.projection_traceInfiniteMap, AdelicGL.finite_ofInfinite]⟩

/-- The archimedean kernels are products of matching local factors. Only
infinite components of the witnessing families are prescribed. -/
def SectionKernelPair (j g : SmoothCompactKernel K (r+1)) : Prop :=
  ∃ (a : ∀ w : Place, (L) w → ℂ) (b : ∀ w : Place, (B) w → ℂ),
    KPSectionInfiniteSlices C a b ∧
    (∀ (v : I) z y, b (.inr v) (inl ((D).localCocycle (.inr v)) z * y) =
      (C.ε.val⁻¹ z : ℂ) * b (.inr v) y) ∧
    (∀ x : G∞, j.val.val x = ∏ v : I, a (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) ∧
    ∀ x : G∞, g.val.val x = kpArchTensor D C.ε.val⁻¹ (fun v => b (.inr v)) (C.traceArchLift hr h1 x)

variable (V : Finset (FinitePlace K))
local notation "W" => {v : P // v ∉ V}
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
variable (j g : SmoothCompactKernel K (r+1))
    (e : ∀ v : FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)

include heK in
private theorem selectedLinearTensor (f : ∀ v : V, SchwartzBruhat ((M) v.val))
    (a : ∀ w : Place, (L) w → ℂ)
    (hi : ∀ v : V, a (.inl v.val) = ⇑(f v))
    (ho : ∀ v ∉ V, a (.inl v) = kpTraceLinearTailUnit (.inl v))
    (hj : ∀ x : G∞, j.val.val x = ∏ v : I, a (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)) :
    linearTensor Q a ∘ (E) = kpLinearRestrictedTest V j (kpLinearCompletionTests e he V f) := by
  have h : e = kpTraceCompletion := funext fun v => kpTraceCompletion.unique v (e v) (he v).1 (heK v)
  subst e
  have h' := kpTraceCompletion.tensor n V a (fun _ => 1) j f (Eventually.of_forall fun _ => rfl)
    (fun v y => by rw [hi v, one_mul]) (fun v hv => by rw [ho v hv, one_smul]) hj
  simpa only [finprod_one, one_smul] using h'

private theorem selectedCoverTensor (u : ∀ v, (G) v → ℂ) (b : ∀ w : Place, (B) w → ℂ)
    (hb : (D).IsGenuineLocalFactors C.ε.val⁻¹ b)
    (ht : (fun v => b (.inl v)) = C.selectedCoverFactors V u)
    (hg : ∀ x : G∞, g.val.val x = kpArchTensor D C.ε.val⁻¹ (fun v => b (.inr v)) (C.traceArchLift hr h1 x)) :
    (D).restrictedTensor b = C.selectedAdelicKernel hr h1 V g u := by
  funext z
  let x := C.traceInfiniteProjection z
  let y := C.traceFinitePart hr h1 z
  have hz : (C.traceArchLift hr h1 x).val * y.val = z := mul_inv_cancel_left _ _
  exact (congrArg ((D).restrictedTensor b) hz.symm).trans
    ((restrictedTensor_split D b hb (C.traceArchLift hr h1 x) y).trans (by rw [ht, ← hg]; rfl))

private theorem selectedTail (a : ∀ w : Place, (L) w → ℂ) (b : ∀ w : Place, (B) w → ℂ)
    (ht : ∀ v ∉ V, a (.inl v) = kpTraceLinearTailUnit (.inl v) ∧
        b (.inl v) = kpTraceTailUnit D C.ε.val (.inl v)) :
    ∀ᶠ w in cofinite, a w = kpTraceLinearTailUnit w ∧ b w = kpTraceTailUnit D C.ε.val w := by
  filter_upwards [(Set.finite_range (Sum.inr : I → Place)).compl_mem_cofinite,
    (V.finite_toSet.image (Sum.inl : P → Place)).compl_mem_cofinite] with w hw hn
  rcases w with v|v
  · exact ht v (fun h => hn ⟨v,h,rfl⟩)
  · exact (hw ⟨v,rfl⟩).elim

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

include hv hV heK in
/-- Attach arbitrary matched Schwartz–Bruhat tests to a pair at infinity.
This produces the exact two adelic kernels before inserting any word. -/
theorem SectionKernelPair.selected (h : C.SectionKernelPair hr h1 j g)
    (f : ∀ v : V, SchwartzBruhat ((M) v.val)) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    ∀ (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v z y, u v (inl ((σ) v) z * y) = (((ε) v).val z : ℂ)⁻¹ * u v y) →
    (∀ v, KPLinearOrbitalMatch (S v) (f v) (u v)) →
    ∃ (a : ∀ w : Place, (L) w → ℂ) (b : ∀ w : Place, (B) w → ℂ), KPSectionWordData C V a b ∧
      linearTensor Q a ∘ (E) = kpLinearRestrictedTest V j (kpLinearCompletionTests e he V f) ∧
      (D).restrictedTensor b = C.selectedAdelicKernel hr h1 V g (fun v => u v) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  intro u hu hm
  obtain ⟨a₀,b₀,hSlice,hb₀,hj,hg⟩ := h
  let a : ∀ w : Place, (L) w → ℂ := Sum.rec
    (fun v => if h : v ∈ V then ⇑(f ⟨v,h⟩) else kpTraceLinearTailUnit (.inl v))
    (fun v => a₀ (.inr v))
  let t := fun v => ⇑(u v)
  let b : ∀ w : Place, (B) w → ℂ := Sum.rec (C.selectedCoverFactors V t) (fun v => b₀ (.inr v))
  have hi (v : V) : a (.inl v.val) = ⇑(f v) := dite_eq_left v.property
  have ho (v : P) (h : v ∉ V) : a (.inl v) = kpTraceLinearTailUnit (.inl v) := dite_eq_right h
  have ht (v : P) (h : v ∉ V) : a (.inl v) = kpTraceLinearTailUnit (.inl v) ∧
      b (.inl v) = kpTraceTailUnit D C.ε.val (.inl v) := ⟨ho v h, dite_eq_right h⟩
  have htail := selectedTail C V a b ht
  have hb : (D).IsGenuineLocalFactors C.ε.val⁻¹ b := by
    constructor
    · rintro (v|v)
      · exact C.selectedCoverCovariance V t hu v
      · exact hb₀ v
    · filter_upwards [htail, eventually_kpNumberFieldTamePlaces (K := K) n] with w hw hw'
      rw [hw.2]
      exact kpTraceTailUnit_on_level D C.ε.val w hw'
  have ha := selectedLinearTensor (n := n) V j e he heK f a hi ho hj
  have hc := selectedCoverTensor C hr h1 V g t b hb rfl hg
  have hl := kpLinearRestrictedTest_regular V j (kpLinearCompletionTests e he V f)
  have hl' : linearTensor Q a = kpLinearRestrictedTest V j (kpLinearCompletionTests e he V f) ∘ (E).symm := by
    funext x
    rw [← ha, Function.comp_apply, Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
  have hu' := selectedAdelicKernel.regular C hr h1 V g hv hV S u hu
  refine ⟨a,b,⟨?_,?_,?_,fun w => ht w.val w.property⟩,ha,hc⟩
  · refine ⟨?_,?_,?_,?_,hb,?_⟩
    · rw [hl']; exact hl.1.1.comp (E).symm.continuous
    · rw [hl']; exact hl.2.1.comp_homeomorph (E).symm.toHomeomorph
    · rw [hc]; exact hu'.1
    · rw [hc]; exact hu'.2
    · filter_upwards [htail] with w hw
      exact ⟨congrFun hw.1,hw.2⟩
  · exact fun x hx s v => hSlice x hx s v
  · intro v h x hx
    let w : V := ⟨v,h⟩
    have hu₁ : b (.inl v) ∘ (WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v).symm = t w := by
      change C.selectedCoverFactors V t v ∘ _ = _
      rw [selectedCoverFactors, dite_eq_left h]
      funext y
      exact congrArg (t w) (MulEquiv.apply_symm_apply _ _)
    rw [hu₁, hi w]
    exact hm w x hx

end KPTraceCoverData
end Langlands.KazhdanPatterson
