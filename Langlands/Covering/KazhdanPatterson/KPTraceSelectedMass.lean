import Langlands.Covering.KazhdanPatterson.KPTraceChartMass
import Langlands.Covering.KazhdanPatterson.KPTraceRealizedCoverBlock
import Langlands.Covering.KazhdanPatterson.KPTraceLinearBox
import Langlands.Covering.KazhdanPatterson.KPSectionCartanPair

/-! # Haar normalization at all selected finite places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global NumberField IsDedekindDomain KTheory
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped Classical NNReal KPTracePlace
attribute [local instance] trivialCoefficientAction
open private mass_relIndex from Langlands.Covering.KazhdanPatterson.KPSectionCartanPair

namespace KPTracePlace
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

/-- The full inverse image of a compact open subgroup has volume equal to the
number of sheets times its linear volume, even when the subgroup does not split. -/
theorem fullVolume (U : OpenSubgroup p.Lin) (hU : IsCompact (U : Set p.Lin)) :
    (p.ν.real {x | x.right ∈ U} : ℂ) = (n : ℂ) * p.μ.real (U : Set p.Lin) := by
  let J := U ⊓ p.D.base
  have hJ : J.toSubgroup ≤ U.toSubgroup := fun _ hx => hx.1
  have hD : J.toSubgroup ≤ p.D.base.toSubgroup := fun _ hx => hx.2
  have hc : IsCompact (J : Set p.Lin) := hU.of_isClosed_subset J.isClosed hJ
  have hi : projection p.G '' (p.D.liftSubgroup J : Set p.E) = (J : Set p.Lin) := by
    ext g
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact p.D.projection_mem_of_mem_liftSubgroup J hx,
      p.D.exists_projection_eq_of_mem J hD⟩
  have hv := kpSheetVolume p.D.isOpenMap_projection (kpLocalSheetMeasure p.D p.ν).choose_spec.2
    (p.D.isOpen_liftSubgroup J) (p.D.isCompact_liftSubgroup J hc)
    (p.D.injOn_projection_liftSubgroup J)
  rw [hi] at hv
  have hv' : p.μ.real (J : Set p.Lin) = p.ν.real (p.D.liftSubgroup J : Set p.E) :=
    congrArg ENNReal.toReal hv
  have hcard : Fintype.card (rootsOfUnity n p.F) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact ((mem_primitiveRoots (NeZero.pos n)).mp p.hζ.choose_spec).card_rootsOfUnity
  have : (p.ν.map (projection p.G)).IsHaarMeasure := Measure.isHaarMeasure_map p.ν _
    p.D.continuous_projection (projection_surjective p.G)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection p.G p.D p.hn)).2
  have he : p.ν.real {x | x.right ∈ U} = (p.ν.map (projection p.G)).real (U : Set p.Lin) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply p.D.continuous_projection.measurable
      U.isOpen.measurableSet]
    rfl
  rw [he, mass_relIndex _ U J hU hJ, kpMap_liftSubgroup p.G p.D J hD p.ν,
    mass_relIndex p.μ U J hU hJ, hv', hcard, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm]

end KPTracePlace

namespace KPTraceCoverData
open GlobalClassFieldTheory.Reciprocity Langlands.Automorphic.GeneralLinearLocalChart
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
local notation "λ₀" => kpLinearCompletionHaar kpTraceCompletion kpTraceCompletion.continuous r
local notation "I" => fun v : Global.FinitePlace K => GeneralLinearGroup.integralSubgroup (Fin (r+1))
  (kpNumberFieldIntegralRings (K := K) (Sum.inl v))
local notation "M" => fun v : Global.FinitePlace K => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩

open scoped CategoryTheory.MonObj in
private local instance (p : Global.FinitePlace K) : ((λ₀) p).IsHaarMeasure :=
  (kpLinearCompletionChart p (kpTraceCompletion p) (kpTraceCompletion.continuous p).1
    (kpTraceCompletion.continuous p).2 r).isHaarMeasure_map (localHaar K r p)

/-- The local change of Haar measure in the linear distribution scalar. -/
def completionFactor {v : Global.FinitePlace K} (d : C.Component v) : ℂ :=
  let μ : Measure (M v) := (C.tracePlace d).μ
  letI : μ.IsHaarMeasure := inferInstanceAs (C.tracePlace d).μ.IsHaarMeasure
  (Measure.haarScalarFactor ((λ₀) v) μ : ℂ)

/-- The completion factor times the volume of the full integral preimage equals the degree. -/
def SelectedMassStatement : Prop :=
  ∀ {v : Global.FinitePlace K} (d : C.Component v),
    ((C.tracePlace d).ν.real {x | (C.traceLocalEquiv v x).right ∈ (I) v} : ℂ) *
      C.completionFactor d = (n : ℂ)

theorem selectedMass : C.SelectedMassStatement := by
  intro v d
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have : T2Space (KTheory.placeCompletion K (.inl v)) := inferInstanceAs (T2Space F)
  have hc : IsCompact (SetLike.coe ((I) v) : Set (GeneralLinear (r+1) (placeCompletion K (.inl v)))) :=
    GeneralLinearGroup.isCompact_integralSubgroup _ _ (isCompact_kpNumberFieldIntegralRings_inl v)
  let U : OpenSubgroup (C.tracePlace d).Lin := ⟨(I) v, GeneralLinearGroup.isOpen_integralSubgroup _ _
    (isOpen_kpNumberFieldIntegralRings (K := K) (.inl v))⟩
  have he : {x : (C.tracePlace d).E | (C.traceLocalEquiv v x).right ∈ (I) v} =
      {x : (C.tracePlace d).E | x.right ∈ U} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, C.traceLocalEquiv_right v x]
    rfl
  have ht : C.completionFactor d * ((C.tracePlace d).μ.real (U : Set (C.tracePlace d).Lin) : ℂ) = 1 := by
    let μ : Measure (M v) := (C.tracePlace d).μ
    have : μ.IsHaarMeasure := inferInstanceAs (C.tracePlace d).μ.IsHaarMeasure
    have h := congrArg Complex.ofReal (kpTraceCompletion.integral_scale (r := r) v μ)
    rw [Complex.ofReal_mul, Complex.ofReal_one] at h
    exact h
  rw [he, (C.tracePlace d).fullVolume U hc, mul_assoc, mul_comm _ (C.completionFactor d), ht, mul_one]

end KPTraceCoverData
end Langlands.KazhdanPatterson
