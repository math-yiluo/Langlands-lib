import Langlands.Covering.KazhdanPatterson.KPTraceRealCentreAverage
import Langlands.Covering.KazhdanPatterson.KPTraceLiftedPowerOrbit

/-! # From matching scalar translates to matching central averages -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open KTheory NumberField GeneralLinear JacquetLanglands BaseChange KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure TraceFormula
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
  {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear (r+1) F)
local notation "T" => (C.datum.localCocycle w)
local notation "E" => (NormalizedTwoCocycle.Extension T)
local notation "Z" => (Subgroup.center E)
local notation "ι" => (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r))
local notation "A" => (C.realPlaceSpinCover hv)
local notation "B" => (baseChange K F (r+1))

variable (v) in
/-- Matching scalar translations by `a` on the linear group and by the Bruhat lift
of the scalar square on the cover, at the same root and with the same sign. -/
def RealScalarMatch (x : GeneralLinear (r+1) K) (b : rootsOfUnity 2 K)
    (f : L → ℂ) (u : E → ℂ) : Prop :=
  ∀ a : Fˣ, kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w b)
    (fun g => f (scalar a * g)) (fun y => u (C.kpInfiniteScalarLift v a * y))

theorem projection_starCoordinate (x : GeneralLinear (r+1) K) (b : rootsOfUnity 2 K) :
    projection T (kpTraceStarCoordinate C x w b) = B x ^ 2 := by
  unfold kpTraceStarCoordinate kpTraceLocalPower
  rw [map_mul, map_mul, projection_kpNthPowerLift]
  change 1 * (1 * _) = _
  rw [one_mul,one_mul]

include hv in
omit [NumberField K] in
private theorem proper_real_completion : ProperSpace v.Completion := by
  let i := InfinitePlace.Completion.isometryEquivRealOfIsReal hv
  constructor
  intro x s
  convert i.toHomeomorph.isProperMap.isCompact_preimage (isCompact_closedBall (i x) s) using 1
  ext y
  simp [Metric.mem_closedBall]

private local instance : TopologicalSpace E := C.topology w
private local instance : IsTopologicalGroup E := C.group w
private local instance : MeasurableSpace Fˣ := borel _
private local instance : BorelSpace Fˣ := ⟨rfl⟩

/-- Uniform rescaling to match central averages for any family of matched scalar translates. -/
theorem exists_realAveragedMatch [MeasurableSpace (Subgroup.center L)] [BorelSpace (Subgroup.center L)]
    [MeasurableSpace Z] [BorelSpace Z]
    (m : Measure (Subgroup.center L)) (p : Measure Z) [m.IsHaarMeasure] [p.IsHaarMeasure]
    (ξ : Subgroup.center L →* ℂˣ) (η : Z →* ℂˣ) (h : C.ArchPowerCharacters v ξ η) :
    ∃ d : ℝ, 0 < d ∧ ∀ (x : GeneralLinear (r+1) K) (b : rootsOfUnity 2 K),
      IsRegularSemisimple (x ^ 2) → ∀ (f : L → ℂ) (u : E → ℂ),
      Continuous f → HasCompactSupport f → Continuous u → HasCompactSupport u →
      (A).IsPositiveSpinRadial u → C.RealScalarMatch v x b f u →
      kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w b)
        (centerAverage m ξ f) (centerAverage p η (fun y => (d : ℂ) * u y)) := by
  let : NormedField F := inferInstanceAs (NormedField v.Completion)
  have : ProperSpace F := proper_real_completion hv
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K (r+1) w
  let l := m.map (ι).symm
  have hl : l.IsHaarMeasure := (ι).symm.isHaarMeasure_map m
  obtain ⟨d,hd,havg⟩ := C.exists_realCentreAverage hv ξ η l p h
  refine ⟨d,hd, fun x b hx f u hf hk hu hs hU ht ν hν hi => ?_⟩
  let χ := ξ.comp (ι).toMonoidHom
  have hχ : Continuous χ := h.1.comp (ι).continuous
  have hm : l.map ι = m := by
    rw [show l = m.map (ι).symm from rfl, Measure.map_map (show Measurable ι from (ι).continuous.measurable)
      (show Measurable (ι).symm from (ι).symm.continuous.measurable),
      show ι ∘ (ι).symm = id from funext (ι).apply_symm_apply, Measure.map_id]
  have hξ : χ.comp (ι).symm.toMonoidHom = ξ := MonoidHom.ext fun z => congrArg ξ ((ι).apply_symm_apply z)
  have he := centerAverage_scalar (Nat.succ_pos r) l χ f
  rw [hm,hξ] at he
  have hreg : IsRegularSemisimple (B x ^ 2) := by
    rw [← map_pow]
    exact isRegularSemisimple_baseChange hx
  have hroot := kpRegular_of_regular_pow hreg
  have hlin := HasCompactScalarOrbitSupport.of_compact (Nat.succ_pos r) hroot hk
  obtain ⟨hc,ha⟩ := havg u hu hU
  have hcov := coverOrbitalIntegral_swap_scalar T (C.proj w) (n := 2)
    (fun z => Subtype.ext z.property) (Nat.succ_pos r) (by decide) hreg
    (C.projection_starCoordinate x b) ν l (C.kpInfiniteScalarLift v) (C.projection_kpInfiniteScalarLift)
    (fun a => (χ a : ℂ)) u hs hc (centerAverage p η (fun y => (d : ℂ) * u y)) (by
      rintro y ⟨z,hz⟩
      apply ha
      rw [C.real_positive_iff_det_square hv,hz,map_pow]
      exact ⟨_,rfl⟩)
  rw [he, hlin.swap_average (Nat.succ_pos r) hroot ν l χ hχ hf, hcov,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [← mul_assoc, ht a ν hν hi, mul_assoc]

end Langlands.KazhdanPatterson.KPTraceCoverData
