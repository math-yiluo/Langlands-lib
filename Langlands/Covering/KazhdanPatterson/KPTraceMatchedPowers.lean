import Langlands.Covering.KazhdanPatterson.KPTracePowerCompressions
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedSelected
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceCoordinates

/-! # Matched families at infinity and insertion of finite tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic ArchimedeanGL
open TraceFormula kpTraceCentreCoordinates
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
variable [Fintype ↥(kpArchimedeanPlaces K)] [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center ((C.datum.localCocycle w).Extension))] [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace ((C.datum.localCocycle w).Extension)]
  (S : KPLinearIndex K r) (α : Measure (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension))
  (m : ∀ w : KTheory.NumberFieldPlace K, Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))) (p : ∀ w : KTheory.NumberFieldPlace K, Measure (Subgroup.center ((C.datum.localCocycle w).Extension)))
  (ξ : ∀ w : KTheory.NumberFieldPlace K, Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)) →* ℂˣ) (η : ∀ w : KTheory.NumberFieldPlace K, Subgroup.center ((C.datum.localCocycle w).Extension) →* ℂˣ)
  (μᵥ : ∀ w : KTheory.NumberFieldPlace K, Measure ((C.datum.localCocycle w).Extension)) (g : ℕ → SmoothCompactKernel K (r+1))
  (f : ℕ → ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ) (U : ℕ → ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ) (s t : ℝ)

/-- Scaled powers with matching at infinity after central averaging. The finite
coordinates in the two local families are arbitrary. -/
def MatchedPowers : Prop :=
  letI := C.topology
  KPTraceLinearPowers S g s ∧ C.CoverPowers α U t ∧
  ∀ k : ℕ, let j := 2*k+1
    (∀ w : NumberField.InfinitePlace K, C.LocalTest (.inr w) (f j (.inr w)) (U j (.inr w))) ∧
    kpTraceInfiniteMatch C (fun w => centerAverage (m w) (ξ w) (f j w))
      (fun w => centerAverage (p w) (η w) (U j w)) ∧
    kpTraceLinearArchSmooth (f j) ∧ kpTraceArchConvolution D μᵥ C.ε.val (U j) ∧
    RealizesKPSourceKernel (f j) (g j)

variable {S α m p ξ η μᵥ g f U s t}
local notation "Z" => Subgroup.center (D).cocycle.Extension
variable {S₀ : Finset (Global.FinitePlace K)} {v₀ v₁ : Global.FinitePlace K}
local notation "W" => {v // v ∉ S₀}
local notation "place₀" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "E" => fun v : S₀ => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
local notation "i" => fun v : S₀ => (Sum.inl v.1 : V)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _

/-- Complete each odd power to the selected tensors, preserving its linear
kernel and every covering coordinate at infinity. -/
theorem MatchedPowers.fill (h : C.MatchedPowers S α m p ξ η μᵥ g f U s t)
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    {ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ} [∀ v : S₀, TopologicalSpace ((E) v)] [∀ v : S₀, IsTopologicalGroup ((E) v)]
    [∀ v : S₀, MeasurableSpace ((E) v)] [∀ v : S₀, MeasurableSpace ((F) v)ˣ]
    {μ : ∀ v, Measure ((F) v)ˣ} {ν : ∀ v, Measure (Subgroup.center ((E) v))}
    {a b : S₀ → ℝ≥0} (ha : ∀ v, C.SelectedScales (S₀ := S₀) v₀ v₁ m p ξ η ω μ ν v (a v) (b v))
    (h₀ : v₀ ∈ S₀) (h₁ : v₁ ∈ S₀) (k : ℕ) :
    letI : ∀ v : S₀, MeasurableSpace ((G) v) := fun _ => borel _
    ∀ d : ∀ v : S₀, KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μ v) (ν v) (ω v)
      (v.1 = v₀) (v.1 = v₁), (∀ v, (d v).HasEllipticSupport) →
    ∃ (f' : ∀ w : V, (L) w → ℂ) (U' : ∀ w : V, B w → ℂ),
      hΔ.Selected C v₀ v₁ m p ξ η μᵥ f' U' ∧
      (∀ v : S₀, f' (i v) = (a v : ℂ) • ((d v).f : (L) (i v) → ℂ)) ∧
      (∀ v : S₀, U' (i v) = C.kpTraceSelectedFactor v.val (b v) (d v).ft) ∧
      RealizesKPSourceKernel f' (g (2*k+1)) ∧
      ∀ w : NumberField.InfinitePlace K, U' (.inr w) = U (2*k+1) (.inr w) := by
  let : ∀ v : S₀, MeasurableSpace ((G) v) := fun _ => borel _
  intro d hd
  obtain ⟨hi,hm,hl,hc,hg⟩ := h.2.2 k
  have hsel := SelectedScales.fillCorrected C hΔ ha h₀ h₁ hi hm hl μᵥ hc d hd
  refine ⟨_,_,hsel,?_,?_,hg,fun _ => rfl⟩
  · intro v
    erw [replaceFinite_of_mem _ _ v.val v.property]
  · intro v
    erw [replaceFinite_of_mem _ _ v.val v.property]

end KPTraceCoverData
end Langlands.KazhdanPatterson
