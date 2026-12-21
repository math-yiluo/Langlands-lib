import Langlands.Covering.KazhdanPatterson.KPTraceDoubleDetection
import Langlands.Covering.KazhdanPatterson.KPTraceComplexMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTraceArchStarSign
import Langlands.Covering.KazhdanPatterson.KPTraceInfiniteScalarCharacters

/-! # Local requirements for matching degree-two powers at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic TraceFormula ArchimedeanGL
open AdelicBlockDeterminantCharacter kpTraceCentreCoordinates KPArchRadial KPArchRadial.ComplexPlace
open NormalizedTwoCocycle.Extension (inl sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped Classical NNReal Matrix.Norms.Operator RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private exists_central_rescaling from Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch
open private continuous_linear continuous_cover from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {hζ : (primitiveRoots 2 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : NumberField.InfinitePlace K)
local notation "V" => KTheory.NumberFieldPlace K
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "F" => (placeCompletion K w)
local notation "T" => ((D).localCocycle w)

/-- Continuity and compatibility at one place, including the scalar lift in Bruhat coordinates. -/
def ArchPowerCharacters (ξ : Subgroup.center ((L) w) →* ℂˣ)
    (η : Subgroup.center ((B) w) →* ℂˣ) : Prop :=
  letI := C.topology
  Continuous ξ ∧ Continuous η ∧
  (∀ b, η ⟨inl T b, (T).inl_mem_center b⟩ = C.ε.val b) ∧
  ∀ a : Fˣ, ∃ hz : C.kpInfiniteScalarLift v a ∈ Subgroup.center ((B) w),
    η ⟨_,hz⟩ = ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) a)

theorem archPowerCharacters_of_global [CompactSpace (AdeleQuotient K)] (S : KPLinearIndex K r)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    (ξ : ∀ i : V, Subgroup.center ((L) i) →* ℂˣ) (η : ∀ i : V, Subgroup.center ((B) i) →* ℂˣ) :
    letI := C.topology
    letI := C.group
    S.val.HasCentralCharacter χ →
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
    C.PlaceCharacters χ Ω ξ η → C.ArchPowerCharacters v (ξ w) (η w) := by
  let := C.topology
  have := C.group
  intro hχ hΩ hplace
  have hs := hplace.infiniteScalarLift C hΩ v
  obtain ⟨rfl,rfl⟩ := hplace.restrictions (centralIdeleCharacter_positive_of_splitCentre hχ S.property)
  refine ⟨continuous_linear χ w,continuous_cover C hΩ.2.1 w,fun b => ?_,hs⟩
  refine Eq.trans ?_ (hΩ.2.2.2.1 b)
  exact congrArg Ω (Subtype.ext ((D).localEmbedding_inl w b))

variable [MeasurableSpace (GeneralLinear (r+1) ℝ)] [BorelSpace (GeneralLinear (r+1) ℝ)]
  (μ : Measure (GeneralLinear (r+1) ℝ)) [μ.IsHaarMeasure]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (ν : Measure (GeneralLinear (r+1) ℂ)) [ν.IsHaarMeasure]
  [MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K (.inr v))))]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inr v)).Extension)]
  [MeasurableSpace (C.datum.localCocycle (.inr v)).Extension]
  (m : Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K (.inr v)))))
  (p : Measure (Subgroup.center (C.datum.localCocycle (.inr v)).Extension))
  (σ : Measure (C.datum.localCocycle (.inr v)).Extension)
  (ξ : Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K (.inr v))) →* ℂˣ)
  (η : Subgroup.center (C.datum.localCocycle (.inr v)).Extension →* ℂˣ)

/-- Match at the odd indices for one infinite place, with the spectral sign of the root. -/
def DoubleMatchAt [@BorelSpace ((B) w) (C.topology w) _] (R : ℝ) (U : ℕ → (B) w → ℂ) : Prop :=
  C.ArchCoverPowersAt v σ U ∧
  ∀ (k : ℕ) (x : GeneralLinear (r+1) K), JacquetLanglands.IsRegularElliptic (x ^ 2) →
    ∀ (h : GeneralLinear (r+1) ℂ) (z : Fin (r+1) → ℂˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * h = diagonalUnits z →
      kpTracePlaceMatch D w x (kpTraceStarCoordinate C x w (kpTraceArchStarSign (by decide) v z))
        (centerAverage m ξ (doubleLinearPower μ ν v R (2*k+1)))
        (centerAverage p η (U (2*k+1)))

theorem exists_doubleMatchAt_complex (hv : v.IsComplex) (R : ℝ)
    [BorelSpace (Subgroup.center ((L) w))] [m.IsHaarMeasure] :
    letI := C.topology
    ∀ [BorelSpace (Subgroup.center ((B) w))] [p.IsHaarMeasure] [BorelSpace ((B) w)]
      [σ.IsHaarMeasure], C.ArchPowerCharacters v ξ η →
      ∃ U, C.DoubleMatchAt v μ ν m p σ ξ η R U := by
  let := C.topology
  have := C.group
  intro _ _ _ _ hc
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K (r+1) w
  obtain ⟨_,_,_⟩ := kpTrace_local_cover_topology T (C.proj w)
  obtain ⟨q,hq,hpair⟩ := exists_centreMeasurePair hv C (Nat.succ_pos r) m
  obtain ⟨d,hd,he⟩ := exists_central_rescaling p q
  have hchar (b : rootsOfUnity 2 K) (a : Fˣ) :
      η (centrePower hv C (b,a)) = C.ε.val b * ξ (scalarToCenter a) := by
    obtain ⟨hz,hz'⟩ := hc.2.2.2 a
    have hx : centrePower hv C (b,a) =
        ⟨inl T b,(T).inl_mem_center b⟩ * (⟨_,hz⟩ : Subgroup.center ((B) w)) := by
      apply Subtype.ext
      rw [centrePower_eq, Subgroup.coe_mul]
      have hpow := C.complex_scalarPower hv a
      rw [C.kpScalarPowerAtPlace_infinite] at hpow
      exact congrArg (inl T b * ·) ((D).localEmbedding_injective w hpow).symm
    rw [hx,map_mul,hc.2.2.1,hz']
    rfl
  refine ⟨fun j => (d : ℂ) • coverPower hv C ν R j, ?_,fun k x hx h z _ => ?_⟩
  · exact ArchCoverPowersAt.rescale C σ _ (d := d) hd (C.archCoverPowersAt_complex hv ν σ R)
  · rw [doubleLinearPower_complex μ ν hv, kpTraceArchStarSign,
      ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hv), he]
    exact IsCentreMeasurePair.powers_match hv C (Nat.succ_pos r) ν hpair ξ η hc.1 hc.2.1
      hchar R _ x hx.isRegularSemisimple

end KPTraceCoverData
end Langlands.KazhdanPatterson
