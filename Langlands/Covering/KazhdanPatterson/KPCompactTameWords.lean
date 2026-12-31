import Langlands.Covering.KazhdanPatterson.KPJointTameWord
import Langlands.Covering.KazhdanPatterson.KPJointFiniteTest
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalWords
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransfer
import Langlands.Covering.KazhdanPatterson.KPTameWordKernel

/-! # Matching compact finite factors under arbitrary tame words -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Global GlobalClassFieldTheory.Reciprocity KTheory IsDedekindDomain Filter
open NumberField hiding FinitePlace InfinitePlace
open GeneralLinear.Iwasawa (diagonalUnits)
open HarmonicAnalysis.Distribution
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "Fv" => fun v => (HeightOneSpectrum.adicAbv K v).Completion
local notation "L" => fun v => GeneralLinear (r+1) ((Fv) v)
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace KPTraceCoverData
open _root_.MeasureTheory Langlands.BaseChange Langlands.Unramified Langlands.Correspondence
open Automorphic CompletionPadic KPSphericalCuspidalFamily
open private linear_letter cover_letter from Langlands.Covering.KazhdanPatterson.KPTraceSphericalWords
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
variable (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
  (ϖ : ∀ w : {v : FinitePlace K // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
  (l : List ({v : FinitePlace K // v ∉ V} × Fin (r+2) × Bool))
local notation "Place" => KTheory.NumberFieldPlace K
local notation "Y" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "B" => fun i => (C.datum.localCocycle i).Extension
local notation "A" => Fin (r+2) × Bool
local notation "ι" => fun w : W => (Sum.inl w.val : Place)
local notation "J" => fun w : W => ⇑(C.traceLocalEquiv w.val)
local notation "G" => fun w : W => ((σ₀) w).Extension
local notation "S" => fun w : W => C.tameSplit w.val (hv w)
local notation "ν" => fun w : W => (Measure.haar : Measure ((G) w))
local notation "U" => fun w : W => kpLiftOpenSubgroup ((σ₀) w) ((S) w)
local notation "hU" => fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
local notation "F" => fun w : W => kpCoverStandardTest ((σ₀) w) ((ν) w) ((U) w) ((hU) w) (ϖ w)

/-- The factors obtained by inserting the covering word with its given
uniformizers and the Haar measures used in `tameWordKernel`. -/
def tameWordFactors (u : ∀ i : Place, (B) i → ℂ) : ∀ i : Place, (B) i → ℂ := by
  let : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  have : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  have : ∀ w, T2Space ((G) w) := fun w => ((S) w).t2Space
  have : ∀ w, LocallyCompactSpace ((G) w) := fun w => ((S) w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology ((G) w) := fun w => localSplit_secondCountableTopology ((σ₀) w) ((S) w)
  let : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  have : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  exact kpTraceCoverInsert («G» := G) ν U hU C.datum F ι J l u

variable {u : ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ}
    {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
local notation "T" => C.tameWordFactors V hv ϖ l

theorem tameWordFactors.away (i : Place) (h : ∀ z ∈ l, i ≠ (ι) z.1) :
    (T) u i = u i := by
  let : ∀ w : W, MeasurableSpace ((G) w) := fun w => @borel _ ((S) w).topology
  unfold tameWordFactors kpTraceCoverInsert
  exact kpTraceInsertWordAt.away _ _ _ _ l u i h

theorem tameWordFactors.genuine (hu : C.datum.IsGenuineLocalFactors C.ε.val⁻¹ u) :
    C.datum.IsGenuineLocalFactors C.ε.val⁻¹ ((T) u) := by
  let : ∀ w : W, MeasurableSpace ((G) w) := fun w => @borel _ ((S) w).topology
  unfold tameWordFactors kpTraceCoverInsert
  exact kpTraceInsertWordAt.genuine _ _ _ _ hu l

theorem tameWordFactors.tensor (hu : C.datum.IsGenuineLocalFactors C.ε.val⁻¹ u) :
    C.datum.restrictedTensor ((T) u) = C.tameWordKernel V hv ϖ l (C.datum.restrictedTensor u) := by
  have he : (fun z : Letter => ⇑(kpFinitePlaceTwistedAdelicEmbedding hζ z.1.val c C.hc C.ρ C.hJ C.s C.hs)) =
      fun z : Letter => C.datum.localEmbedding ((ι) z.1) ∘ (J) z.1 :=
    funext (fun z => funext (C.traceLocalEquiv_embedding z.1.val))
  let : ∀ w : W, MeasurableSpace ((G) w) := fun w => @borel _ ((S) w).topology
  unfold tameWordFactors kpTraceCoverInsert tameWordKernel
  dsimp only
  rw [he]
  exact kpTraceInsertWordAt.tensor _ _ _ _ hu l

private local instance (v : FinitePlace K) : T2Space (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r
local notation "X" => fun w : W => FiniteLocalGL K (r+1) w.val
local notation "μ" => fun w : W => sphericalHaar (padicField w.val) r
local notation "p" => fun w : W => kpTraceLinearCoordinate (r := r) w.val
local notation "b" => fun (w : W) (y : A) => ⇑(kpTraceLinearLetter (w,y))
local notation "d" => fun (w : W) (y : A) => ⇑(kpTraceWordTest ν U hU F (w,y))

private theorem linear_unit (v : FinitePlace K) :
    kpTraceLinearTailUnit (r := r+1) (.inl v) = kpIntegralUnitFunction («F» := (Fv) v) := by
  funext x
  change (if x ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings (.inl v))
    then (1 : ℂ) else 0) = _
  rw [kpNumberFieldIntegralRings_finite_eq v]
  rfl

private theorem cover_unit (w : W) :
    kpTraceTailUnit C.datum C.ε.val (.inl w.val) =
      kpCoveredIntegralUnitFunction ((σ₀) w) ((S) w) ((ε) w.val).val ∘ (C.traceLocalEquiv w.val).symm := by
  have he : kpTraceTailUnit C.datum C.ε.val (.inl w.val) ∘ (C.traceLocalEquiv w.val) =
      kpCoveredIntegralUnitFunction ((σ₀) w) ((S) w) ((ε) w.val).val :=
        KPSectionFinitePair.covered_unit_eq C w.val (hv w)
  rw [← he, Function.comp_assoc, MulEquiv.self_comp_symm, Function.comp_id]

theorem linearInsert_away (i : Place) (h : ∀ z ∈ l, i ≠ (ι) z.1) :
    kpTraceLinearInsert l f i = f i := by
  unfold kpTraceLinearInsert
  exact kpTraceInsertWordAt.away _ _ _ _ l f i h

open GeneralLinear.Iwasawa (IsUniformizingElement)

/-- Every finite place matches after inserting the same word on the two sides.
At an outside place the original factors are the compact units. -/
theorem tameWordFactors.finiteMatch (hr : 0 < r)
    (hϖ : ∀ w : W, IsUniformizingElement (ValuativeRel.valuation ((Fv) w.val)) (ϖ w))
    (hi : ∀ v ∈ V, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v)))
    (ht : ∀ w : W, f ((ι) w) = kpTraceLinearTailUnit ((ι) w) ∧
      u ((ι) w) = kpTraceTailUnit C.datum C.ε.val ((ι) w)) (v : FinitePlace K) :
    kpTraceFiniteMatch C v (kpTraceLinearInsert l f (.inl v)) ((T) u (.inl v)) := by
  by_cases h : v ∈ V
  · have ha : ∀ z ∈ l, Sum.inl v ≠ (ι) z.1 := fun z _ he => z.1.property (Sum.inl.inj he ▸ h)
    rw [linearInsert_away V l _ ha, tameWordFactors.away C V hv ϖ l _ ha]
    exact hi v h
  let w : W := ⟨v,h⟩
  let : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  have : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  have : ∀ w, T2Space ((G) w) := fun w => ((S) w).t2Space
  have : ∀ w, LocallyCompactSpace ((G) w) := fun w => ((S) w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology ((G) w) := fun w => localSplit_secondCountableTopology ((σ₀) w) ((S) w)
  let : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  have : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  have inj : Function.Injective (ι) := fun _ _ he => Subtype.ext (Sum.inl.inj he)
  have el := kpTraceInsertWordAt.place («X» := X) («G» := Y) μ ι inj p b l f w
  have er := kpTraceInsertWordAt.place («X» := G) («G» := B) ν ι inj J d l u w
  rw [show kpTraceLinearInsert l f (.inl v) = _ from el, show (T) u (.inl v) = _ from er,
    (ht w).1, (ht w).2, linear_unit, cover_unit C V hv w]
  dsimp only
  erw [linear_letter (r := r) w, cover_letter («G» := G) ν U hU F w]
  exact C.tameCompactWordMatch w.val (hv w) kpSphericalOrbitalTransfer (by omega)
    ((ν) w) ((U) w) ((hU) w) rfl (hϖ w) _

end KPTraceCoverData
end Langlands.KazhdanPatterson
