import Langlands.Covering.KazhdanPatterson.KPFixedCentreArchMeasures
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRadialTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetectingInfinity
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchingTensor

/-! # Detecting the source with a matching pair at infinity -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic BaseChange JacquetLanglands
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (w : KTheory.NumberFieldPlace K) :
    MeasurableSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := borel _
private local instance (w : KTheory.NumberFieldPlace K) :
    BorelSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := ⟨rfl⟩
local notation "P" => Global.FinitePlace K

local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "u₀" => kpTraceTailUnit D C.ε.val
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
namespace KPTraceCoverData
open KPArchRadial
variable [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle w).Extension)]

/-- A single pair of archimedean tests gives orbital matching after
averaging and detects the source for all sufficiently large finite sets. -/
def HasDetectingOrbitalPair (S : KPLinearIndex K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Subgroup.center (D).cocycle.Extension →* ℂˣ) (σ₀ : Measure (Subgroup.center H))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  (∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (f (.inr v)) (u (.inr v))) ∧
    C.MatchesAtInfinity .orbital (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) ∧
    HasKPDetectingInfinity S χ σ₀ m f

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    [∀ w : KTheory.NumberFieldPlace K, BorelSpace (Subgroup.center (C.datum.localCocycle w).Extension)]
    {α : Measure ℝ≥0ˣ} {σ₀ : Measure (Subgroup.center (AdelicGL.determinantNormOne K (r+1)))}
    {τ : Measure (Subgroup.center (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum))}
    {m : ∀ w : KTheory.NumberFieldPlace K, Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))}
    {p : ∀ w : KTheory.NumberFieldPlace K, Measure (Subgroup.center (C.datum.localCocycle w).Extension)}
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    {b t : ℂ} {ψ : Subgroup.center (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum) →* ℂˣ}
    [α.IsHaarMeasure] [σ₀.IsHaarMeasure]
    {S : KPLinearIndex K r}
    {S : KPLinearIndex K r}

omit [BorelSpace (AdelicGL.determinantNormOne K (r+1))] [α.IsHaarMeasure] [σ₀.IsHaarMeasure] in
/-- The outside spherical units, tame targets and detecting tuple can all
be taken on the same finite set, and on every enlargement. -/
theorem HasDetectingOrbitalPair.eventually_data
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hd : C.HasDetectingOrbitalPair S χ Ω σ₀ m p f u)
    (h : C.RealizesRestrictedTensor α σ₀ τ m p b t χ Ω ψ)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n S.val v (e v))
    (hχ : S.val.HasCentralCharacter χ) :
    ∀ᶠ Y : Finset P in atTop, C.HasTameTargetsOutside e S.val Ω Y ∧
      C.HasOutsideUnits Y (kpTensorCentralAverages m ((χ') χ) l₀)
        (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u₀) ∧
      HasKPSourceDetection S.val S.property ((ω) χ) σ₀ m
        (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
          | .inl v => (l₀) (.inl v)
          | .inr v => f (.inr v))) Y := by
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ S.property
  have ha := C.eventually_tameTargetsOutside e S.val Ω he heK S.property hs hloc hχ h.1
  have hu := (h.restrictedAverages C).eventually_units C hpos h.1
  exact ha.and (hu.and hd.2.2.2)

variable [IsTotallyComplex K]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]

/-- The pair can be chosen to be the first convolution powers at infinity.
The radii are independent of all finite tests. -/
theorem RealizesRestrictedTensor.exists_detectingOrbitalPair
    (h : C.RealizesRestrictedTensor α σ₀ τ m p b t χ Ω ψ) (hb : b ≠ 0)
    (hm : HasArchCentreMeasures C m p) (hχ : S.val.HasCentralCharacter χ)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ (R : NumberField.InfinitePlace K → ℝ) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ),
      HasArchPowerFactors C μ R 1 f u ∧ HasKPInfiniteSourceTrace S f ∧
      C.HasDetectingOrbitalPair S χ Ω σ₀ m p f u := by
  obtain ⟨R,hR⟩ := exists_archPowerFactors_sourceTrace C μ S hs
  obtain ⟨f,u,hfu,_,_⟩ := HasArchPowerFactors.extend C μ R 1
    (fun v => (l₀) (.inl v)) (fun v => (u₀) (.inl v))
  have ht := hR f u hfu
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ S.property
  exact ⟨R,f,u,hfu,ht,hfu.localTest,hfu.averagedMatch hm hpos h.1,
    h.detectingInfinity C hb hχ (fun v => ⟨(hfu.localTest v).1,(hfu.localTest v).2.1⟩) ht⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
