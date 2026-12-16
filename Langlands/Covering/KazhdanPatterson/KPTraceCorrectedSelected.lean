import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedFixed
import Langlands.Covering.KazhdanPatterson.KPTraceSelectedFamily

/-! # Selecting the two tensors with corrected spherical factors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
set_option maxRecDepth 8192
variable {S₀ : Finset (Global.FinitePlace K)} {v₀ v₁ : Global.FinitePlace K}
local notation "W" => {v // v ∉ S₀}
local notation "place₀" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

/-- Conditions on a pair of tensors with supercuspidal and elliptic places in
`S₀`, using the corrected units at all finite places outside `S₀`. -/
def CorrectedPlaces.Selected
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀) (v₀ v₁ : Global.FinitePlace K)
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))] [∀ w : V, MeasurableSpace (B w)]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (μᵥ : ∀ w : V, Measure (B w)) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  letI := C.topology
  let g := fun w => centerAverage (m w) (ξ w) (f w)
  let k := fun w => centerAverage (p w) (η w) (u w)
  v₀ ∈ S₀ ∧ v₁ ∈ S₀ ∧
  hΔ.Units C m p f u ∧
  (∀ v ∈ S₀, C.SelectedTest v (v = v₀) (v = v₁)
    (f (.inl v)) (g (.inl v)) (u (.inl v)) (k (.inl v))) ∧
  (∀ w : NumberField.InfinitePlace K, C.LocalTest (.inr w) (f (.inr w)) (u (.inr w))) ∧
  kpTraceInfiniteMatch C g k ∧ kpTraceLinearArchSmooth f ∧ kpTraceArchConvolution D μᵥ C.ε.val u


section Assembly
open Langlands.Automorphic.ContinuousRationalFunctions
open Langlands.Correspondence
private local instance scalarCentralRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance scalarCentralStableAddCommGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralRealizationAddCommGroup {d : ℕ} (S : OperatorRealization K d) :
    AddCommGroup S.Space := Submodule.addCommGroup _

/-- Extract matching with a common tail and the analytic hypotheses for
both operators from the selected tests and ordinary sphericity. -/
theorem RealizesTensor.assembleCorrected [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r} (hχ : S.HasCentralCharacter χ)
    (hs : ∀ v ∉ S₀, ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v k f = f)
    {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    [∀ w : V, MeasurableSpace (B w)]
    {μᵥ : ∀ w : V, Measure (B w)} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hsel : hΔ.Selected C v₀ v₁ m p ξ η μᵥ f u) :
    C.MatchingWithTail S₀ m p ξ η f u ∧ kpTraceLinearRegularity f ∧ C.CoverRegularity μᵥ u := by
  let := C.topology
  let := C.group
  obtain ⟨h₀,h₁,ht,hsel',hi,hm,hl,hc⟩ := hsel
  obtain ⟨ha,hb⟩ := (hsel' v₀ h₀).2.2.2.2.1 rfl
  obtain ⟨hf,hu,hz⟩ := (hsel' v₁ h₁).2.2.2.2.2 rfl
  have hsub {v} (h : v ∉ T₀) : v ∉ S₀ := fun hv => h (hΔ.1 hv)
  have htail : C.TameOutside m p ξ η (T₀.disjSum Finset.univ) f u := by
    refine h.tameOutside C hχ hΔ.2.1 (fun v hv' => hv ⟨v,hsub hv'⟩)
      (fun v hv' => hs v (hsub hv')) (fun v hv' => (ht ⟨v,hsub hv'⟩).1) ?_
    intro v hv'
    let w : W := ⟨v,hsub hv'⟩
    exact (ht w).2.trans (C.correctedCoverUnit_trivial w.val (hv w) _ (hΔ.2.2 w).1 ((hΔ.2.2 w).2 hv'))
  have hout (w : W) : C.LocalTest ((place₀) w) (f ((place₀) w)) (u ((place₀) w)) := by
    rw [(ht w).1,(ht w).2]
    let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w.val).Completion)) :=
      inferInstanceAs (MeasurableSpace (Subgroup.center ((L) ((place₀) w))))
    exact C.localTest_corrected w.val (hv w) (m ((place₀) w)) (p ((place₀) w)) (hΔ.2.2 w).1
  have hlc (v : Global.FinitePlace K) : IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v)) := by
    by_cases h : v ∈ S₀
    · exact ⟨(hsel' v h).2.1,(hsel' v h).2.2.1⟩
    let w : W := ⟨v,h⟩
    change IsLocallyConstant (f ((place₀) w)) ∧ IsLocallyConstant (u ((place₀) w))
    rw [(ht w).1,(ht w).2]
    have he := C.localCoverChange_homeo w.val (hv w) (hΔ.2.2 w).1
    have constant_scale {X : Type} [TopologicalSpace X] {f : X → ℂ} (a : ℂ)
        (hf : IsLocallyConstant f) : IsLocallyConstant (a • f) := hf.comp (fun x => a * x)
    refine ⟨constant_scale _ (kpTraceLinearTailUnit_test (r := r+1) w.val).1,?_⟩
    let e := C.localCoverChange w.val (hΔ.2.2 w).1.equiv
    unfold correctedCoverUnit scaledCoverUnit
    exact (constant_scale _ (C.tameUnit_test w.val (hv w)).1).comp_continuous
      (e.toEquiv.continuous_symm_iff.mpr he.isOpenMap)
  refine ⟨?_,⟨hl,fun v => (hlc v).1,v₀,ha⟩,?_⟩
  · refine ⟨⟨_,htail,?_⟩,?_,⟨v₁,h₁,?_,hm,⟨v₁,hz⟩,hf,hu⟩,v₁,h₁,hz⟩
    · rintro (v|w) _
      · by_cases h' : v ∈ S₀
        · exact (hsel' v h').1
        · exact hout ⟨v,h'⟩
      · exact hi w
    · exact fun w => linear_unramified w.val hχ (hs w.val w.property) _ (h.2.2.2.1 w.val)
    · exact fun v hv' => (hsel' v (Finset.inl_mem_disjSum.mp hv')).2.2.2.1
  · exact ⟨fun v => (hlc v).2,hc,v₀,hb⟩

end Assembly

omit [NeZero n] in
/-- Insert the ordinary unit at every finite place before installing the selected pairs. -/
def linearBackground [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (f : ∀ w : V, (L) w → ℂ) : ∀ w : V, (L) w → ℂ
  | .inl v => @scaledLinearUnit K _ _ r v (ms (.inl v)) (m (.inl v))
  | .inr w => f (.inr w)

/-- Keep the infinite tests and set the covering factors outside `S₀` to the
modified units. The values in `S₀` are overwritten by `replaceFinite`. -/
def CorrectedPlaces.coverBackground
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀) [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) (u : ∀ w : V, B w → ℂ) : ∀ w : V, B w → ℂ
  | .inl v => if h : v ∉ S₀ then C.correctedCoverUnit v (p (.inl v)) (hΔ.2.2 ⟨v,h⟩).1.equiv else u (.inl v)
  | .inr w => u (.inr w)

local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "E" => fun v : S₀ => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
local notation "i" => fun v : S₀ => (Sum.inl v.1 : V)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _

/-- Keep the same outside corrections, scales and infinite tests while varying
all selected elliptically supported local pairs. -/
theorem SelectedScales.fillCorrected
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    [msL : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))] [∀ w : V, MeasurableSpace (B w)]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ} [∀ v : S₀, TopologicalSpace ((E) v)] [∀ v : S₀, IsTopologicalGroup ((E) v)]
    [∀ v : S₀, MeasurableSpace ((E) v)] [∀ v : S₀, MeasurableSpace ((F) v)ˣ]
    {μ : ∀ v, Measure ((F) v)ˣ} {ν : ∀ v, Measure (Subgroup.center ((E) v))}
    {a b : S₀ → ℝ≥0} (ha : ∀ v, C.SelectedScales (S₀ := S₀) v₀ v₁ m p ξ η ω μ ν v (a v) (b v))
    (h₀ : v₀ ∈ S₀) (h₁ : v₁ ∈ S₀) {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hi : ∀ w : NumberField.InfinitePlace K, C.LocalTest (.inr w) (f (.inr w)) (u (.inr w)))
    (hm : kpTraceInfiniteMatch C (fun w => centerAverage (m w) (ξ w) (f w))
      (fun w => centerAverage (p w) (η w) (u w)))
    (hl : kpTraceLinearArchSmooth f) (μᵥ : ∀ w : V, Measure (B w)) :
    letI := C.topology
    kpTraceArchConvolution D μᵥ C.ε.val u →
    letI : ∀ v : S₀, MeasurableSpace ((G) v) := fun _ => borel _
    ∀ d : ∀ v : S₀, KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μ v) (ν v) (ω v)
      (v.1 = v₀) (v.1 = v₁), (∀ v, (d v).HasEllipticSupport) →
    hΔ.Selected C v₀ v₁ m p ξ η μᵥ
      (replaceFinite (Y := fun w => (L) w → ℂ) (linearBackground m f)
        (fun v : S₀ => (a v : ℂ) • ((d v).f : (L) (i v) → ℂ)))
      (replaceFinite (Y := fun w => B w → ℂ) (hΔ.coverBackground C p u)
        (fun v : S₀ => C.kpTraceSelectedFactor v.val (b v) (d v).ft)) := by
  let := C.topology
  intro hc
  let : ∀ v : S₀, MeasurableSpace ((G) v) := fun _ => borel _
  intro d hd
  refine ⟨h₀,h₁,?_,?_,hi,hm,hl,hc⟩
  · intro w
    erw [replaceFinite_of_notMem _ _ w.val w.property, replaceFinite_of_notMem _ _ w.val w.property]
    exact ⟨rfl,by simp only [CorrectedPlaces.coverBackground,dite_eq_left w.property]⟩
  · intro v hv
    dsimp only
    erw [replaceFinite_of_mem _ _ v hv, replaceFinite_of_mem _ _ v hv]
    exact (ha ⟨v,hv⟩).2.2 (d ⟨v,hv⟩) (hd ⟨v,hv⟩)

end KPTraceCoverData
end Langlands.KazhdanPatterson
