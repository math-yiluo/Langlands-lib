import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-! # Rational powers and the determinant correction in the adelic cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Global GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "A" => rootsOfUnity n K
local notation "X" => RationalGL K r

/-- The determinant correction with values in the common coefficient group. -/
def kpTraceDeterminantCorrection (hζ : (primitiveRoots n K).Nonempty) (c : ℤ) (x : X) (v : V) : A :=
  let d := determinant (BaseChange.baseChange K (F v) r x)
  WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v d d ^ (-(c * ((n * (n - 1) / 2 : ℕ) : ℤ)))

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)

private theorem correction_eq (x : X) (v : V) :
    kpTraceDeterminantCorrection hζ c x v =
      (placeSteinbergSymbol hζ v
        (Units.map (algebraMap K (F v)).toMonoidHom (determinant x))
        (Units.map (algebraMap K (F v)).toMonoidHom (determinant x))) ^
          (-(c * ((n * (n - 1) / 2 : ℕ) : ℤ))) := by
  unfold kpTraceDeterminantCorrection
  dsimp only
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  simp only [BaseChange.baseChange, determinant, Matrix.GeneralLinearGroup.map_det]
  rfl

private theorem finite_pairing_support (a : Kˣ) : Function.HasFiniteMulSupport
    (fun v : V => placeSteinbergSymbol hζ v (Units.map (algebraMap K (F v)).toMonoidHom a)
      (Units.map (algebraMap K (F v)).toMonoidHom a)) := by
  apply eventually_cofinite.mp
  filter_upwards [eventually_placeSteinbergSymbol_units hζ, eventually_units_map_mem_placeUnits a]
    with v hv ha
  exact hv _ ha _ ha

theorem kpTraceDeterminantCorrection_finite (x : X) :
    Function.HasFiniteMulSupport (kpTraceDeterminantCorrection hζ c x) := by
  refine (finite_pairing_support hζ (determinant x)).subset ?_
  intro v hv he
  dsimp only at he
  exact hv ((correction_eq hζ c x v).trans (by rw [he, one_zpow]))

theorem kpTraceDeterminantCorrection_product (x : X) :
    (∏ᶠ v, kpTraceDeterminantCorrection hζ c x v) = 1 := by
  simp_rw [correction_eq]
  let p : A →* A := zpowGroupHom (-(c * ((n * (n - 1) / 2 : ℕ) : ℤ)))
  exact (p.map_finprod (finite_pairing_support hζ (determinant x))).symm.trans
    ((congrArg p (finprod_placeSteinbergSymbol hζ (determinant x) (determinant x))).trans (map_one p))

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) (rootsOfUnity n K))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)

/-- The raw power lift at a place of a rational matrix. -/
def kpTraceLocalPower (x : X) (v : V) : (D.localCocycle v).Extension :=
  kpNthPowerLift (D.localCocycle v) n (BaseChange.baseChange K (F v) r x)

include hσ in
theorem kpTraceLocalPower_eq (x : X) {y : D.RestrictedLocalCovers} (hy : D.coverMap y = σ x) (v : V) :
    kpTraceLocalPower D x v = y v ^ n := by
  have he : projection (D.localCocycle v) (y v) = BaseChange.baseChange K (F v) r x := by
    change (y v).right = _
    rw [← kpAdelicGLEval_projection_coverMap D, hy, hσ, kpAdelicGLEval_rational]
    rfl
  rw [pow_eq_kpNthPowerLift _ (fun a : A => Subtype.ext (show a.val ^ n = 1 from a.property)), he]
  rfl

include hσ in
/-- A finitely supported family of corrections of product one leaves the
image in the adelic cover equal to the rational lift of the power. -/
theorem kpTraceLocalPower_corrected (x : X) (u : V → A) (hu : Function.HasFiniteMulSupport u)
    (hp : (∏ᶠ v, u v) = 1) :
    ∃ z : D.RestrictedLocalCovers, D.coverMap z = σ (x ^ n) ∧
      ∀ v, z v = inl (D.localCocycle v) (u v) * kpTraceLocalPower D x v := by
  let k : D.RestrictedLocalCovers := ⟨fun v => inl (D.localCocycle v) (u v), by
    filter_upwards [show ∀ᶠ v in cofinite, u v = 1 from eventually_cofinite.mpr hu] with v hv
    rw [hv, map_one]
    exact (D.liftedLevel v).one_mem⟩
  have hk : D.coverMap k = 1 := (D.mem_ker_coverMap_iff k).mpr ⟨fun _ => rfl, hp⟩
  obtain ⟨y,hy⟩ := D.coverMap_surjective (σ x)
  refine ⟨k * y ^ n, by rw [map_mul, hk, one_mul, map_pow, hy, map_pow], fun v => ?_⟩
  rw [kpTraceLocalPower_eq D σ hσ x hy v, RestrictedProduct.mul_apply, RestrictedProduct.pow_apply]
  rfl

include hσ in
/-- Inserting the determinant correction and any additional reciprocal sign
family realizes the rational power on the adelic cover. -/
theorem kpTraceLocalPower_product (x : X) (u : V → A) (hu : Function.HasFiniteMulSupport u)
    (hp : (∏ᶠ v, u v) = 1) :
    ∃ z : D.RestrictedLocalCovers, D.coverMap z = σ (x ^ n) ∧ ∀ v,
      z v = inl (D.localCocycle v) (kpTraceDeterminantCorrection hζ c x v) *
        (inl (D.localCocycle v) (u v) * kpTraceLocalPower D x v) := by
  have hd := kpTraceDeterminantCorrection_finite hζ c x
  obtain ⟨z,hz,he⟩ := kpTraceLocalPower_corrected D σ hσ x
    (fun v => kpTraceDeterminantCorrection hζ c x v * u v) (hd.mul hu)
    (by rw [finprod_mul_distrib hd hu, kpTraceDeterminantCorrection_product, hp, one_mul])
  exact ⟨z,hz,fun v => by rw [he, map_mul, mul_assoc]⟩

end Langlands.KazhdanPatterson
