import Langlands.Covering.KazhdanPatterson.KPTraceRealScalarSquare
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicScalarPower

/-! # Log coordinates for the real scalar square lift -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open KTheory NumberField WeilHilbertSymbol GeneralLinear Langlands.Archimedean
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
  {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear (r+1) F)
local notation "G" => (GeneralLinear (r+1) ℝ)
local notation "T" => (C.datum.localCocycle w)
local notation "E" => (NormalizedTwoCocycle.Extension T)
local notation "Q" => (kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ w)
local notation "e" => (kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs w)
local notation "D" => (C.realPlaceSpinCover hv)
local notation "φ" => (realPlaceRingEquiv hv)
private local instance : TopologicalSpace E := C.topology w

/-- Logarithm of the absolute value of a unit in the real completion. -/
def realLogScalar (a : Fˣ) : ℝ := Real.log |φ (a : F)|

private theorem model_scalar_val (a : Fˣ) :
    (realLinearModel hv (r+1) (scalar a)).val = Matrix.diagonal (fun _ => φ (a : F)) := by
  change (Matrix.diagonal (fun _ : Fin (r+1) => (a : F))).map φ = _
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

private theorem model_scalar_pos (a : Fˣ) (ha : 0 < φ (a : F)) :
    realLinearModel hv (r+1) (scalar a) = torus (fun _ => realLogScalar hv a) := by
  apply Units.ext
  rw [model_scalar_val, torus_val]
  simp only [realLogScalar, abs_of_pos ha, Real.exp_log ha]

theorem model_scalar_left (a : Fˣ) (f : G → ℂ)
    (hf : ∀ k : unitaryCompact ℝ (r+1), ∀ g, f (k.val * g) = f g) (g : G) :
    f (realLinearModel hv (r+1) (scalar a) * g) =
      f (torus (fun _ => realLogScalar hv a) * g) := by
  have ha := (map_ne_zero_iff _ (φ).injective).mpr a.ne_zero
  rcases lt_or_gt_of_ne ha with hn|hp
  · have hk : (-1 : G) ∈ unitaryCompact ℝ (r+1) := by
      rw [mem_unitaryCompact_iff]
      change star (-1 : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) * (-1) = 1
      simp
    have he : realLinearModel hv (r+1) (scalar a) =
        (-1 : G) * torus (fun _ => realLogScalar hv a) := by
      apply Units.ext
      rw [model_scalar_val, Units.val_mul, torus_val]
      change _ = (-1 : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) * _
      rw [neg_one_mul, Matrix.diagonal_neg]
      simp only [realLogScalar, abs_of_neg hn, Real.exp_log (neg_pos.mpr hn), neg_neg]
    rw [he,mul_assoc]
    exact hf ⟨_,hk⟩ _
  · rw [model_scalar_pos hv a hp]

private theorem scalar_pos_square (a : Fˣ) (ha : 0 < φ (a : F)) (y : E)
    (hy : projection T y = scalar a) : C.kpInfiniteScalarLift v a = y ^ 2 := by
  have hr := (real_pairing_radical hv hζ a).mpr ((real_pos_iff_square hv a).mp ha) a
  have h := scalarPowerLift_eq_corrected_pow Q (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w) c
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w) 2 a
  rw [hr,map_one,one_pow,inv_one,map_one,one_mul] at h
  apply (e).injective
  rw [kpInfiniteScalarLift, MulEquiv.apply_symm_apply, map_pow,
    pow_eq_kpNthPowerLift Q (n := 2) (fun z => Subtype.ext z.property), h]
  have he : projection Q (e y) = scalar a :=
    (kpNumberFieldLocalBruhatEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs w y).trans hy
  rw [he]; rfl

private theorem scalar_pos_log (a : Fˣ) (ha : 0 < φ (a : F)) :
    C.kpInfiniteScalarLift v a = (D).lift (fun _ => 2 * realLogScalar hv a, 1) := by
  let t := fun _ : Fin (r+1) => realLogScalar hv a
  have hp : projection T ((D).lift (t,1)) = scalar a := by
    apply (realLinearModel hv (r+1)).injective
    rw [← C.realPlaceSpinCover_proj hv, (D).proj_lift, Subgroup.coe_one, mul_one,
      model_scalar_pos hv a ha]
  have he : conjTorus (-t) 1 = 1 := by
    apply Subtype.ext
    change torus (-t) * 1 * torus (- -t) = 1
    rw [mul_one,Langlands.Global.RankinSelbergGlobal.RealIwasawa.torus_neg (-t),mul_inv_cancel]
  rw [C.scalar_pos_square hv a ha _ hp, sq, (D).lift_mul, he, one_mul]
  simp only [two_mul]; rfl

theorem kpInfiniteScalarLift_log (a : Fˣ) :
    C.kpInfiniteScalarLift v a = (D).lift (fun _ => 2 * realLogScalar hv a, 1) := by
  have ha := (map_ne_zero_iff _ (φ).injective).mpr a.ne_zero
  rcases lt_or_gt_of_ne ha with hn|hp
  · have hp : 0 < φ ((-a : Fˣ) : F) := by simpa using hn
    have he : C.kpInfiniteScalarLift v a = C.kpInfiniteScalarLift v (-a) := by
      unfold kpInfiniteScalarLift scalarPowerLift
      rw [neg_sq]
    rw [he,C.scalar_pos_log hv _ hp]
    simp only [realLogScalar, Units.val_neg, map_neg, abs_neg]
  · exact C.scalar_pos_log hv a hp

end Langlands.KazhdanPatterson.KPTraceCoverData
