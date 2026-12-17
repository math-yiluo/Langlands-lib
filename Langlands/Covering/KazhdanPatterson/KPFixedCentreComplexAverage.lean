import Langlands.Covering.KazhdanPatterson.KPFixedCentreComplexScalars
import Langlands.Covering.KazhdanPatterson.KPArchComplexInput

/-! # Averaged orbital matching at a complex place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
open KTheory NumberField BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.GeneralLinear Langlands.Analysis
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => Langlands.GeneralLinear r F
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "Z" => Subgroup.center E
local notation "A" => rootsOfUnity n K
local notation "X" => Langlands.GeneralLinear r K
local notation "B" => baseChange K F r
local notation "e" => linearModel hv r
local notation "β" => centrePower hv C

private local instance : TopologicalSpace E := C.topology w
private local instance : IsTopologicalGroup E := C.group w
private local instance : MeasurableSpace Fˣ := borel _
private local instance : BorelSpace Fˣ := ⟨rfl⟩

variable [MeasurableSpace (Subgroup.center (Langlands.GeneralLinear r (placeCompletion K (.inr v))))]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inr v)).Extension)]
  (hr : 0 < r)
local notation "ι" => scalarCenterContinuousEquiv (R := F) hr

/-- Central measure compatibility for comparing the full covered average and
the ordinary scalar average at a complex place. -/
def IsCentreMeasurePair (m : Measure (Subgroup.center L)) (p : Measure Z) : Prop :=
  ∀ (φ : Z → ℂ) (ψ : Fˣ → ℂ), Continuous φ → Continuous ψ →
    (∀ b a, φ (β (b,a)) = ψ a) → (∫ z, φ z ∂p) = ∫ a, ψ a ∂m.map (ι).symm

variable [BorelSpace (Subgroup.center (Langlands.GeneralLinear r (placeCompletion K (.inr v))))]

theorem exists_centreMeasurePair [BorelSpace Z] (m : Measure (Subgroup.center L)) [m.IsHaarMeasure] :
    ∃ p : Measure Z, p.IsHaarMeasure ∧ IsCentreMeasurePair hv C hr m p := by
  have := (ι).symm.isHaarMeasure_map m
  exact exists_centreMeasure hv C hr (m.map (ι).symm)

private theorem average_scalar (m : Measure (Subgroup.center L)) (χ : Subgroup.center L →* ℂˣ)
    (hχ : Continuous χ) (f : L → ℂ) (hf : Continuous f) :
    centerAverage m χ f = glCentralAverage (m.map (ι).symm) (χ.comp scalarToCenter) f := by
  funext g
  have hc : Continuous (fun a : Fˣ => f (scalar a * g) * (χ (ι a) : ℂ)) :=
    (hf.comp (scalarContinuous.continuous.mul continuous_const)).mul
      (Units.continuous_val.comp (hχ.comp (ι).continuous))
  refine Eq.trans ?_ (integral_map (ι).symm.continuous.measurable.aemeasurable hc.aestronglyMeasurable).symm
  apply integral_congr_ae
  filter_upwards with z
  change f (z.val * g) * (χ z : ℂ) = f ((ι ((ι).symm z)).val * g) * (χ (ι ((ι).symm z)) : ℂ)
  rw [ContinuousMulEquiv.apply_symm_apply]

omit [MeasurableSpace (Subgroup.center (Langlands.GeneralLinear r (placeCompletion K (.inr v))))]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inr v)).Extension)] in
private theorem cover_integrand (b : A) (a : Fˣ) (g : E) (f : G → ℂ)
    (h : phase hv C g = 1) (χ : Subgroup.center L →* ℂˣ) (η : Z →* ℂˣ)
    (hη : η (β (b,a)) = C.ε.val b * χ (scalarToCenter a)) :
    coverTest hv C f ((β (b,a)).val * g) * (η (β (b,a)) : ℂ) =
      f (e (scalar (a ^ n)) * project hv C g) * (χ (scalarToCenter a) : ℂ) := by
  have hp : phase hv C (β (b,a)).val = (C.ε.val b)⁻¹ := by
    rw [centrePower_eq, map_mul, phase_inl, phase_power, mul_one]
    rfl
  have hq : project hv C (β (b,a)).val = e (scalar (a ^ n)) := rfl
  rw [coverTest, map_mul, hp, h, mul_one, map_mul, hq, hη, Units.val_mul]
  rw [mul_mul_mul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

omit [BorelSpace (Subgroup.center (Langlands.GeneralLinear r (placeCompletion K (.inr v))))] in
theorem IsCentreMeasurePair.coverIntegral {m : Measure (Subgroup.center L)} {p : Measure Z}
    (h : IsCentreMeasurePair hv C hr m p) (χ : Subgroup.center L →* ℂˣ) (η : Z →* ℂˣ)
    (hc : Continuous χ) (hd : Continuous η)
    (hη : ∀ b a, η (β (b,a)) = C.ε.val b * χ (scalarToCenter a))
    (x : X) (ν : Measure (LeftQuotient (glCentralizer (B x))))
    (f : G → ℂ) (hf : Continuous f) :
    coverOrbitalIntegral S (B x) (kpTraceStarCoordinate C x w 1) ν (centerAverage p η (coverTest hv C f)) =
      orbitalIntegral (B x) ν (glCentralAverage (m.map (ι).symm) (χ.comp scalarToCenter)
        (fun y => f (e y ^ n))) := by
  rw [star_eq_power hv C]
  apply integral_congr_ae
  filter_upwards with z
  let y := Quotient.out z
  let g := (sectionMap S y)⁻¹ * sectionMap S (B x) ^ n * sectionMap S y
  have hχ : phase hv C g = 1 := by
    unfold g
    rw [map_mul, map_mul, map_inv, phase_power, mul_one, inv_mul_cancel]
  have he : project hv C g = e (y⁻¹ * B x * y) ^ n := by
    have hp (l : L) : project hv C (sectionMap S l) = e l := rfl
    unfold g
    rw [map_mul, map_mul, map_inv, map_pow, hp, hp, map_mul, map_mul, map_inv]
    simpa only [inv_inv] using (_root_.conj_pow (a := (e y)⁻¹) (b := e (B x)) (i := n)).symm
  conv => rhs; rw [← Quotient.out_eq z]
  refine h (fun t => coverTest hv C f (t.val * g) * (η t : ℂ))
    (fun a => f (e (scalar a * (y⁻¹ * B x * y)) ^ n) * (χ (ι a) : ℂ)) ?_ ?_ ?_
  · exact ((continuous_coverTest hv C hf).comp (continuous_subtype_val.mul continuous_const)).mul
      (Units.continuous_val.comp hd)
  · exact (hf.comp (((e).continuous.comp (scalarContinuous.continuous.mul continuous_const)).pow n)).mul
      (Units.continuous_val.comp (hc.comp (ι).continuous))
  · intro b a
    rw [cover_integrand hv C b a g f hχ χ η (hη b a), he, ← map_pow (e), ← map_pow (e),
      (show Commute (scalar a) (y⁻¹ * B x * y) from Matrix.GeneralLinearGroup.scalar_commute _ _).mul_pow,
      map_pow scalar, map_mul (e)]
    rfl

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]

/-- The linear and covered convolution powers still match on regular powers
after full central averaging with compatible characters and measures. -/
theorem IsCentreMeasurePair.powers_match {m : Measure (Subgroup.center L)} [m.IsHaarMeasure] {p : Measure Z}
    (h : IsCentreMeasurePair hv C hr m p) (χ : Subgroup.center L →* ℂˣ) (η : Z →* ℂˣ)
    (hc : Continuous χ) (hd : Continuous η)
    (hη : ∀ b a, η (β (b,a)) = C.ε.val b * χ (scalarToCenter a))
    (R : ℝ) (j : ℕ) (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
      (centerAverage m χ (linearPower hv μ n R j)) (centerAverage p η (coverPower hv C μ R j)) := by
  let : NormedField F := inferInstanceAs (NormedField v.Completion)
  have : ProperSpace F := proper_completion hv
  have : SecondCountableTopology L := (e).toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  have : LocallyCompactSpace L := (e).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have := (ι).symm.isHaarMeasure_map m
  have hreg : IsRegularSemisimple (B x ^ n) := by
    rw [← map_pow]
    exact isRegularSemisimple_baseChange hx
  have hroot := kpRegular_of_regular_pow hreg
  let T := compactlySupportedMulConvolutionPowers μ (radialTarget r R) j
  let t (g : G) := ((n : ℂ) ^ r)⁻¹ ^ j * T g
  have ht : Continuous t := continuous_const.mul T.continuous
  have hk : HasCompactSupport t := T.hasCompactSupport.mul_left (f := fun _ => ((n : ℂ) ^ r)⁻¹ ^ j)
  have hs : HasCompactScalarOrbitSupport (B x) (targetPowerPullback hv μ n R j) := by
    have he : targetPowerPullback hv μ n R j = fun y => (t ∘ (e)) (y ^ n) := by
      funext y
      rw [Function.comp_apply, map_pow]
      rfl
    rw [he]
    exact HasCompactScalarOrbitSupport.of_power hr (NeZero.pos n) hreg (hk.comp_homeomorph (e).toHomeomorph)
  obtain ⟨hl,hk',_⟩ := linearPower_input hv μ n R j
  intro ν hν hi
  rw [average_scalar hr m χ hc _ hl, coverPower,
    IsCentreMeasurePair.coverIntegral hv C hr h χ η hc hd hη x ν t ht]
  exact (powers_scalar_transfer hv μ n R j x hx).average hr hroot hl
    (HasCompactScalarOrbitSupport.of_compact hr hroot hk')
    (ht.comp ((e).continuous.pow n)) hs (m.map (ι).symm) (χ.comp scalarToCenter)
    (hc.comp (ι).continuous) ν hi

end Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
