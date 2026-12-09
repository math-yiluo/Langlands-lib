import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement
import Langlands.Representation.Induction.BinaryProduct

/-! # The spherical Whittaker identity in rank zero -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory NumberField _root_.MeasureTheory
open GeneralLinear (permutationInversions)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 0) A)
  (hA : ∀ a : A, a ^ n = 1)
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)
  (hH : IsKPLocalMaximalAbelianFamily D H) (v : NumberFieldPlace K)

local notation "F" => placeCompletion K v
local notation "E" => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "T" => kpLocalTorusPreimage D v
local notation "w₀" => (Fin.revPerm (n := 0))
local notation "W" => permutationInversions 0 w₀⁻¹

include hH in
/-- In rank zero the torus cover is the coefficient group, and the Jacquet integral
evaluates the section at the given torus element. -/
theorem kpLocalSphericalWhittaker_rankZero (hv : v ∈ kpNumberFieldTamePlaces n)
    (χ : H v →* ℂˣ) (hχ : ∀ a : H v, a.val ∈ D.liftedLevel v → χ a = 1)
    (μ : @Measure F (borel F)) (ψ : AddChar F Circle)
    (cv : E → ℂ) (hcv : ∀ (a : H v) (u : E), u ∈ T → cv (a.val * u) = (χ a : ℂ)⁻¹ * cv u) :
    ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf T)),
      cv (Quotient.out x).1 * kpLocalJacquetIntegral D hA v μ ψ
        (kpLocalSphericalVector D hA v (H v) χ) (Quotient.out x).1 =
      kpWhittakerCorrection 0 {v} * cv 1 := by
  let : Subsingleton (GeneralLinear 0 F) := GeneralLinear.subsingleton_of_rank_eq_zero rfl
  have hT : T = ⊤ := by
    apply top_unique
    intro x _
    change projection (D.localCocycle v) x ∈
      (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range
    rw [Subsingleton.elim (projection (D.localCocycle v) x) 1]
    exact Subgroup.one_mem _
  have hinl (x : E) : x = inl (D.localCocycle v) x.left :=
    NormalizedTwoCocycle.Extension.ext rfl (Subsingleton.elim _ _)
  have hcomm (x y : E) : x * y = y * x := calc
    _ = inl (D.localCocycle v) x.left * inl (D.localCocycle v) y.left :=
      congrArg₂ (· * ·) (hinl x) (hinl y)
    _ = inl (D.localCocycle v) y.left * inl (D.localCocycle v) x.left := by
      rw [← map_mul, ← map_mul, mul_comm x.left y.left]
    _ = _ := congrArg₂ (· * ·) (hinl y).symm (hinl x).symm
  have htop : H v = ⊤ := top_unique (hH.2.2.1 v ⊤ le_top hT.ge fun x _ y _ => hcomm x y)
  let Q := Quotient (QuotientGroup.rightRel ((H v).subgroupOf T))
  have hQ (x y : Q) : x = y := by
    induction x, y using Quotient.inductionOn₂
    rename_i a b
    apply Quotient.sound
    apply (QuotientGroup.rightRel_apply (s := (H v).subgroupOf T)).mpr
    change (↑(b * a⁻¹) : E) ∈ H v
    rw [htop]
    exact Subgroup.mem_top _
  let q : Q := Quotient.mk _ 1
  let u := q.out
  let a : H v := ⟨u.val, htop.ge (Subgroup.mem_top _)⟩
  let f := kpLocalSphericalVector D hA v (H v) χ
  have hfu : f u.val = (χ a : ℂ) := by
    simpa only [Subgroup.coe_one, mul_one] using
      kpLocalSphericalVector_apply D hA v χ hv (hH.1 v) hχ a 1 1
  have hcu : cv u.val = (χ a : ℂ)⁻¹ * cv 1 := by
    simpa only [mul_one] using hcv a 1 (Subgroup.one_mem T)
  let : MeasurableSpace F := borel F
  let : IsEmpty W := ⟨fun ij => Fin.elim0 ij.val.1⟩
  let : Subsingleton (GeneralLinear.upperUnipotent 0 F) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim x.val y.val)⟩
  have hw : sectionMap (D.localCocycle v) (GroupScheme.GeneralLinear.permGL F w₀) = 1 := by
    rw [show GroupScheme.GeneralLinear.permGL F w₀ = 1 from Subsingleton.elim _ _]
    rfl
  have hN (Y : W → F) : kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent w₀ Y) = 1 := by
    rw [show weylInversionUnipotent w₀ Y = 1 from Subsingleton.elim _ _, map_one]
  have hJ : kpLocalJacquetIntegral D hA v μ ψ f u.val = f u.val := by
    simp [kpLocalJacquetIntegral, hw, hN, simpleRootEntrySum, Measure.pi_of_empty (x := isEmptyElim)]
  rw [finsum_eq_single _ q (fun x hx => (hx (hQ x q)).elim)]
  change cv u.val * kpLocalJacquetIntegral D hA v μ ψ f u.val = kpWhittakerCorrection 0 {v} * cv 1
  have hT₀ : kpWhittakerCorrection 0 {v} = 1 := by cases v <;> simp [kpWhittakerCorrection]
  rw [hT₀, one_mul, hJ, hfu, hcu]
  have hχa : (χ a : ℂ) ≠ 0 := (χ a).ne_zero
  calc
    (χ a : ℂ)⁻¹ * cv 1 * (χ a : ℂ) = cv 1 * ((χ a : ℂ)⁻¹ * (χ a : ℂ)) := by ring
    _ = cv 1 := by rw [inv_mul_cancel₀ hχa, mul_one]

end Langlands.KazhdanPatterson
