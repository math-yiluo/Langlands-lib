import Langlands.Covering.KazhdanPatterson.KPTraceFactoredPair
import Langlands.Covering.KazhdanPatterson.KPTraceTensorSupport
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.KPLocalLiftedIwahori

/-! # Central averages of level units on the unit determinant locus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global KTheory NumberField IsDedekindDomain
open GeneralLinear (scalar determinant)
open GlobalClassFieldTheory.Reciprocity
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)

/-- The integral subgroup indicator in the local coordinates of the adelic linear group. -/
def kpTraceLinearTailUnit (w : V) (x : (L) w) : ℂ := if x ∈ (I) w then 1 else 0

private theorem central_integral (hr : r ≠ 0) (w : V) (z : (L) w)
    (hz : z ∈ Subgroup.center ((L) w)) (hd : kpTraceUnitDetAt w z) : z ∈ (I) w := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a,rfl⟩ := hz
  unfold kpTraceUnitDetAt at hd
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hd
  cases w with
  | inl v =>
    let F := (HeightOneSpectrum.adicAbv K v).Completion
    have he : O (.inl v) = FML.ringOfIntegers F := kpNumberFieldIntegralRings_finite_eq v
    change scalar a ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O (.inl v))
    rw [he] at hd ⊢
    rw [← diagonalUnits_const_eq_scalar]
    apply (diagonalUnits_mem_integralSubgroup_iff (F := F) (fun _ : Fin r => (a : Fˣ))).mpr
    exact fun _ => mem_unitGroup_of_pow_mem (F := F) hr ((mem_unitGroup_iff_mem_ringOfIntegers (F := F) _).mpr hd)
  | inr v =>
    rw [GeneralLinearGroup.mem_integralSubgroup]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩

private theorem central_mul_integral_iff (hr : r ≠ 0) (w : V) (z x : (L) w)
    (hz : z ∈ Subgroup.center ((L) w)) (hx : kpTraceUnitDetAt w x) :
    z * x ∈ (I) w ↔ z ∈ (I) w ∧ x ∈ (I) w := by
  refine ⟨fun h => ?_, fun h => ((I) w).mul_mem h.1 h.2⟩
  have hd := determinant_mem_unitSubgroup (O w) h
  rw [map_mul] at hd
  have hu := (O w).toSubmonoid.units.mul_mem hd ((O w).toSubmonoid.units.inv_mem hx)
  rw [mul_inv_cancel_right] at hu
  have hi := central_integral hr w z hz hu
  exact ⟨hi, by simpa using ((I) w).mul_mem (((I) w).inv_mem hi) h⟩

private theorem average_of_mul {Y : Type*} [Group Y] [MeasurableSpace (Subgroup.center Y)]
    (μ : Measure (Subgroup.center Y)) (ω : Subgroup.center Y →* ℂˣ) (f : Y → ℂ)
    (h : centerAverage μ ω f 1 = 1) (x : Y)
    (hm : ∀ z : Subgroup.center Y, f (z.val * x) = f z.val * f x) :
    centerAverage μ ω f x = f x := by
  calc
    _ = centerAverage μ ω f 1 * f x := by
      rw [centerAverage,centerAverage,← integral_mul_const]
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      rw [hm, mul_one, mul_right_comm]
    _ = _ := by rw [h, one_mul]

theorem kpTraceLinearTailUnit_average (hr : r ≠ 0) (w : V)
    [MeasurableSpace (Subgroup.center ((L) w))] (μ : Measure (Subgroup.center ((L) w)))
    (ω : Subgroup.center ((L) w) →* ℂˣ) (h : centerAverage μ ω (kpTraceLinearTailUnit w) 1 = 1)
    (x : (L) w) (hx : kpTraceUnitDetAt w x) :
    centerAverage μ ω (kpTraceLinearTailUnit w) x = kpTraceLinearTailUnit w x := by
  apply average_of_mul μ ω _ h
  intro z
  simp only [kpTraceLinearTailUnit, central_mul_integral_iff hr w z.val x z.property hx]
  split_ifs <;> simp_all

variable {n : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "E" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r

theorem kpTraceTailUnit_average (hr : r ≠ 0) (ε : A →* ℂˣ) (w : V) (hw : J w = (I) w)
    [MeasurableSpace (Subgroup.center (E w))] (μ : Measure (Subgroup.center (E w)))
    (ω : Subgroup.center (E w) →* ℂˣ) (h : centerAverage μ ω (kpTraceTailUnit D ε w) 1 = 1)
    (x : E w) (hx : kpTraceUnitDetAt w x.right) :
    centerAverage μ ω (kpTraceTailUnit D ε w) x = kpTraceTailUnit D ε w x := by
  apply average_of_mul μ ω _ h
  intro z
  have hz := (D.localCocycle w).right_mem_center z.property
  have he := central_mul_integral_iff hr w z.val.right x.right hz hx
  simp only [kpTraceTailUnit, NormalizedTwoCocycle.Extension.mul_right, he]
  by_cases hu : z.val.right ∈ (I) w ∧ x.right ∈ (I) w
  · have hc : D.localCocycle w (z.val.right, x.right) = 1 :=
      D.trivialOn w ⟨_, hw.symm ▸ hu.1⟩ ⟨_, hw.symm ▸ hu.2⟩
    have hl : (z.val * x).left = z.val.left * x.left := by
      change z.val.left * x.left * D.localCocycle w (z.val.right,x.right) = _
      rw [hc, mul_one]
    rw [ite_eq_left hu, ite_eq_left hu.1, ite_eq_left hu.2, hl, map_mul, mul_inv, Units.val_mul]
  · rw [ite_eq_right hu]
    by_cases hz' : z.val.right ∈ (I) w
    · rw [ite_eq_right (show x.right ∉ (I) w from fun hi => hu ⟨hz',hi⟩), mul_zero]
    · rw [ite_eq_right hz', zero_mul]

open NormalizedTwoCocycle.Extension (inl_mul_sectionMap sectionMap)

variable [NeZero n]

/-- Genuine factors supported over the levels almost everywhere agree there
with the prescribed covered unit functions. -/
theorem kpTraceTailUnit_of_genuine (ε : A →* ℂˣ) {u : ∀ w, E w → ℂ}
    (hu : D.IsGenuineLocalFactors ε⁻¹ u)
    (hs : ∀ᶠ w in cofinite, ∀ x, u w x ≠ 0 → x.right ∈ J w) :
    ∀ᶠ w in cofinite, u w = kpTraceTailUnit D ε w := by
  filter_upwards [hu.eventually_eq_one,hs,eventually_adelicTameLinearLevel_eq (K := K) n r]
    with w h1 hS hw
  funext x
  unfold kpTraceTailUnit
  by_cases hx : x.right ∈ (I) w
  · have hm : sectionMap (D.localCocycle w) x.right ∈ D.liftedLevel w :=
      (D.mem_liftedLevel_iff w _).mpr ⟨rfl,hw.symm ▸ hx⟩
    rw [ite_eq_left hx, ← inl_mul_sectionMap _ x, hu.genuine, h1 _ hm, mul_one,
      inl_mul_sectionMap]
    rfl
  · rw [ite_eq_right hx]
    exact by_contra fun hn => hx (by simpa only [hw] using hS x hn)

local notation "H" => AdelicGL.determinantNormOne K r
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)

set_option maxHeartbeats 600000 in
/-- It suffices to normalize the local central averages at one if the original
factors are the level units almost everywhere. -/
theorem kpTraceFactoredPair.of_centerAverage (hr : r ≠ 0) (ε : A →* ℂˣ)
    [∀ w, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w, MeasurableSpace (Subgroup.center (E w))]
    (m : ∀ w, Measure (Subgroup.center ((L) w))) (μ : ∀ w, Measure (Subgroup.center (E w)))
    (ω : ∀ w, Subgroup.center ((L) w) →* ℂˣ) (ψ : ∀ w, Subgroup.center (E w) →* ℂˣ)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, E w → ℂ) (F : H → ℂ) (U : M → ℂ)
    (hf : ∀ᶠ w in cofinite, ∀ x, f w x = if x ∈ J w then 1 else 0)
    (hu : D.IsGenuineLocalFactors ε⁻¹ u)
    (hs : ∀ᶠ w in cofinite, ∀ x, u w x ≠ 0 → x.right ∈ J w)
    (h1 : ∀ᶠ w in cofinite, centerAverage (m w) (ω w) (f w) 1 = 1)
    (h2 : ∀ᶠ w in cofinite, centerAverage (μ w) (ψ w) (u w) 1 = 1)
    (hF : ∀ a : AdelicGL K r, F ((kpTraceNormSplit hr).symm a).2 =
      ∏ᶠ w, centerAverage (m w) (ω w) (f w) (kpAdelicGLEval r w a))
    (hU : ∀ a : D.RestrictedLocalCovers, U (q (D.coverMap a)) =
      ∏ᶠ w, centerAverage (μ w) (ψ w) (u w) (a w)) :
    kpTraceFactoredPair D hr ε (fun w => centerAverage (m w) (ω w) (f w))
      (fun w => centerAverage (μ w) (ψ w) (u w)) F U := by
  refine ⟨hF,hU,?_⟩
  filter_upwards [hf,kpTraceTailUnit_of_genuine D ε hu hs,h1,h2,
    eventually_adelicTameLinearLevel_eq (K := K) n r] with w hfw huw hf1 hu1 hw
  have he : f w = kpTraceLinearTailUnit w := by
    funext x
    rw [hfw,hw]; rfl
  rw [he] at hf1 ⊢
  rw [huw] at hu1 ⊢
  exact ⟨kpTraceLinearTailUnit_average hr w _ _ hf1, kpTraceTailUnit_average D hr ε w hw _ _ hu1⟩

end Langlands.KazhdanPatterson
