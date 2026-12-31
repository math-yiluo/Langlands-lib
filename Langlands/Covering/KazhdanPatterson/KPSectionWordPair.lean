import Langlands.Covering.KazhdanPatterson.KPCompactTameWords
import Langlands.Covering.KazhdanPatterson.KPEllipticSectionPeriods
import Langlands.Covering.KazhdanPatterson.KPTracePowerCoordinate
import Langlands.Covering.KazhdanPatterson.KPLinearWordKernel

/-! # Split tensor comparison after inserting arbitrary tame Hecke words -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open BaseChange TraceFormula Automorphic CompletionPadic Unramified Correspondence
open GeneralLinearGroupPoints KPSphericalCuspidalFamily Filter kpTraceCentreCoordinates
open JacquetLanglands QuotientIntegration HarmonicAnalysis ArchimedeanGL
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
    (V : Finset (FinitePlace K))
local notation "D" => C.datum
local notation "Place" => KTheory.NumberFieldPlace K
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "B" => fun w => ((D).localCocycle w).Extension
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)

/-- Conditions on a single pair of tensors, before the finite word is chosen. -/
structure KPSectionWordData (f : ∀ i : Place, (L) i → ℂ) (u : ∀ i : Place, (B) i → ℂ) : Prop where
  pair : KPSectionTensorPair C f u
  slices : KPSectionInfiniteSlices C f u
  inside : ∀ v ∈ V, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v))
  outside : ∀ w : W, f (.inl w.val) = kpTraceLinearTailUnit (.inl w.val) ∧
    u (.inl w.val) = kpTraceTailUnit D C.ε.val (.inl w.val)

variable {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
    {u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ}
    (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (l : List ({v : FinitePlace K // v ∉ V} × Fin (r+2) × Bool))
local notation "X" => fun s : Letter => FiniteLocalGL K (r+1) s.1.val
local notation "ν" => fun s : Letter => sphericalHaar (padicField s.1.val) r
local notation "i" => fun s : Letter => (Sum.inl s.1.val : Place)
local notation "p" => fun s : Letter => kpTraceLinearCoordinate (r := r) s.1.val
local notation "b" => fun s : Letter => ⇑(kpTraceLinearLetter (r := r) s)
local notation "j" => fun s : Letter => ⇑(kpLinearPlaceMap K r s.1.val)
local notation "e" => adelicHomeomorph K (r+1)
local notation "F" => kpTraceLinearInsert l f
local notation "U" => C.tameWordFactors V hv ϖ l u

private local instance (v : FinitePlace K) : T2Space (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r
private local instance (w : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle w).Extension := C.topology w
private local instance (w : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle w).Extension := C.group w
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

/-- The ordinary restricted tensor changes by the adelic convolution word. -/
theorem KPSectionTensorPair.linear_word (h : KPSectionTensorPair C f u) :
    linearTensor Q F = kpTraceInsertWord («X» := X) ν (fun s => (e) ∘ (j) s) b l (linearTensor Q f) := by
  have ht : ∀ᶠ w : Place in cofinite, ∀ k ∈ (J) w, f w k = 1 := by
    filter_upwards [h.2.2.2.2.2, eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hw hl k hk
    rw [hl] at hk
    rw [hw.1 k, ite_eq_left hk]
  rw [kpTraceLinearInsert, kpTraceInsertWordAt.linear ν i p b Q ht,
    show (fun s y => Q (RestrictedProduct.mulSingle J ((i) s) ((p) s y))) =
      (fun s => (e) ∘ (j) s) from funext fun s => funext fun y => kpTraceLinearCoordinate.single n s.1.val y]

section Linear
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _

/-- Identification with the test in the ordinary labelled word trace. -/
theorem KPSectionTensorPair.linear_word_kernel (h : KPSectionTensorPair C f u)
    (g : SmoothCompactKernel K (r+1))
    (a : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
    (ha : linearTensor Q f ∘ (e) = kpLinearRestrictedTest V g a) :
    linearTensor Q F ∘ (e) = ⇑(kpLinearWordKernel g a l) := by
  rw [h.linear_word C V l]
  refine (kpTraceInsertWord.comp_hom («X» := X) ν (e).toMonoidHom j b l _).trans ?_
  change kpTraceInsertWord («X» := X) ν j b l (linearTensor Q f ∘ (e)) = _
  rw [ha]
  rfl
end Linear

variable [T2Space (AdelicGL K (r+1))]

/-- Insertion changes only finitely many factors and preserves the analytic hypotheses. -/
theorem KPSectionTensorPair.insert_word (h : KPSectionTensorPair C f u) :
    KPSectionTensorPair C F U := by
  have hj : ∀ s : Letter, Continuous ((e) ∘ (j) s) := fun s => kpTraceLinearCoordinate.continuous s.1.val
  have ht := kpTraceInsertWord.test («X» := X) ν hj (fun s => (kpTraceLinearLetter s).continuous)
    (fun s => (kpTraceLinearLetter s).hasCompactSupport) h.1 h.2.1 l
  have hc := KPTraceCoverData.tameWordKernel.spec C V hv ϖ l h.2.2.1 h.2.2.2.1
  rw [← h.linear_word C V l] at ht
  rw [← KPTraceCoverData.tameWordFactors.tensor C V hv ϖ l h.2.2.2.2.1] at hc
  refine ⟨ht.1, ht.2, hc.1, hc.2.1, KPTraceCoverData.tameWordFactors.genuine C V hv ϖ l h.2.2.2.2.1, ?_⟩
  filter_upwards [h.2.2.2.2.2, (l.finite_toSet.image (i)).compl_mem_cofinite] with w hw hn
  have ha : ∀ s ∈ l, w ≠ (i) s := fun s hs he => hn ⟨s,hs,he.symm⟩
  rw [KPTraceCoverData.linearInsert_away V l w ha, KPTraceCoverData.tameWordFactors.away C V hv ϖ l w ha]
  exact hw

omit [T2Space (AdelicGL K (r+1))] in
theorem KPSectionInfiniteSlices.insert_word (h : KPSectionInfiniteSlices C f u) :
    KPSectionInfiniteSlices C F U := by
  intro x hx t v
  have ha : ∀ s ∈ l, Sum.inr v ≠ (i) s := fun _ _ => Sum.inr_ne_inl
  rw [KPTraceCoverData.linearInsert_away V l _ ha, KPTraceCoverData.tameWordFactors.away C V hv ϖ l _ ha]
  exact h x hx t v

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
variable [LocallyCompactSpace (AdelicGL K (r+1))] [SecondCountableTopology (AdelicGL K (r+1))]
  [T2Space (AdelicGL.determinantNormOne K (r+1))] [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))] [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  (m : Measure (AdelicGL.determinantNormOne K (r+1))) [m.IsHaarMeasure] [m.IsMulRightInvariant]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

/-- A single set of local hypotheses yields the split orbital relation for every word. -/
theorem KPSectionWordData.relation (h : KPSectionWordData C V f u) (hr : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c)
    (hϖ : ∀ w : W, GeneralLinear.Iwasawa.IsUniformizingElement
      (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w))
    {x : RationalGL K (r+1)} (hx : IsRegularElliptic (x ^ n)) :
    KPSectionTensorRelation C (Nat.succ_pos r) m α F U x hx := by
  have ho : Odd n := Nat.coprime_two_right.mp (h1 2 (by decide) (by omega)).1
  obtain ⟨z,hz,ha,hj⟩ := kpTraceStarFamily_of_odd C x ho
  apply kpSectionTensorRelation_of_match C (Nat.succ_pos r) m α (h.pair.insert_word C V hv ϖ l) hx z hz
  rintro t (v | v)
  · rw [kpSectionLinearSlice_finite, kpSectionCoverSlice_finite]
    exact kpTraceFiniteMatch.to_place C v
      (KPTraceCoverData.tameWordFactors.finiteMatch C V hv ϖ l hr hϖ h.inside h.outside v) hx.1 (hj v)
  · rw [ha]
    exact h.slices.insert_word C V hv ϖ l x hx.1 t v

end Langlands.KazhdanPatterson
