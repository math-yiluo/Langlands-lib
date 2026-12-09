import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts

/-! # The real root power character in a double cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open private eval_kpPlaceIdeleInclusion from Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower

open Langlands.Global Langlands.GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (sectionMap)
open scoped Classical RestrictedProduct commutatorElement

attribute [local instance] trivialCoefficientAction

universe u w

private theorem commutator_sq_mul_commutator_eq_one {G : Type*} [Group G] {b z : G}
    (hb : b ^ 2 ∈ Subgroup.center G) (hc : ⁅⁅z, b⁆, b⁆ ∈ Subgroup.center G)
    (hc₂ : ⁅⁅z, b⁆, b⁆ ^ 2 = 1) : ⁅z, b⁆ ^ 2 * ⁅⁅z, b⁆, b⁆ = 1 := by
  have hconj : ⁅z, b⁆ * b = z * b * z⁻¹ := by simp [commutatorElement_def]
  have hsq : (⁅z, b⁆ * b) ^ 2 = b ^ 2 := by
    rw [hconj, show (z * b * z⁻¹) ^ 2 = z * b ^ 2 * z⁻¹ by
      simp only [pow_two]
      group,
      Subgroup.mem_center_iff.mp hb z, mul_inv_cancel_right]
  have hpow := mul_pow_mul_commutatorElement_pow_choose hc 2
  simp only [show (2 : ℕ).choose 2 = 1 by decide, pow_one, hsq] at hpow
  have h : ⁅z, b⁆ ^ 2 = ⁅⁅z, b⁆, b⁆ := by
    apply mul_right_cancel (b := b ^ 2)
    rw [← hpow, Subgroup.mem_center_iff.mp hb ⁅⁅z, b⁆, b⁆]
  rw [h, ← pow_two, hc₂]

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K

private theorem eval_diagonal (v : V) (d : Fin r → (Adeles K)ˣ) :
    kpAdelicGLEval r v (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) d) =
      Iwasawa.diagonalUnits (fun k => Units.map (kpAdeleEval v).toMonoidHom (d k)) := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [kpAdelicGLEval_apply_val]
  change kpAdeleEval v (Matrix.diagonal (fun k => (d k : Adeles K)) a b) =
    Matrix.diagonal (fun k => kpAdeleEval v (d k)) a b
  by_cases hab : a = b <;> simp [hab]

private theorem eval_sign (v : V) (i : Fin r) :
    kpAdelicGLEval r v (kpSignMatrix K i) =
      Iwasawa.diagonalUnits (Pi.mulSingle i (-1 : (F v)ˣ)) := by
  have hneg : Units.map (kpAdeleEval v).toMonoidHom (-1) = -1 := by
    apply Units.ext
    change kpAdeleEval v (-1) = -1
    simp
  rw [kpSignMatrix, eval_diagonal]
  congr 1
  funext k
  rw [Pi.apply_mulSingle (fun _ => Units.map (kpAdeleEval v).toMonoidHom)
    (fun _ => map_one _), hneg]

private theorem sign_sq (i : Fin r) : kpSignMatrix K i ^ 2 = 1 := by
  change (GroupScheme.GeneralLinear.coordinateDiagonalUnits (Adeles K) i (-1)) ^ 2 = 1
  rw [← map_pow, neg_one_sq, map_one]

private theorem eval_coroot (v : V) (i j : Fin r) (x : Ideles K) :
    kpAdelicGLEval r v (kpCorootMatrix i j x) =
      Iwasawa.diagonalUnits (kpCorootTuple i j (Units.map (kpAdeleEval v).toMonoidHom x)) := by
  rw [kpCorootMatrix, MonoidHom.comp_apply, eval_diagonal, kpCorootTuple_map]

private theorem commutator_permutation_sign (L : Type u) [Field L] (i j : Fin r) :
    ⁅permutation r L (Equiv.swap i j), Iwasawa.diagonalUnits (Pi.mulSingle i (-1 : Lˣ))⁆ =
      Iwasawa.diagonalUnits (kpCorootTuple i j (-1 : Lˣ)) := by
  have hswap : (fun k => (Pi.mulSingle i (-1 : Lˣ) : Fin r → Lˣ) ((Equiv.swap i j)⁻¹ k))
      = Pi.mulSingle j (-1) := by
    funext k
    simp only [Pi.mulSingle_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_eq, Equiv.swap_apply_left]
  rw [commutatorElement_def, permutation_mul_diagonalUnits, hswap, mul_inv_cancel_right,
    ← map_inv, ← map_mul, kpCorootTuple_apply]
  rw [← Pi.mulSingle_inv, inv_neg, inv_one, mul_comm]

variable {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) 2) r) A)

local notation "p" => kpNumberFieldAdelicProjection D

/-- In degree two the root-power element over a sign idele supported at one place is the identity. -/
theorem kpRootPowerElement_placeSign_eq_one (c : ℤ) (hA : ∀ a : A, a ^ 2 = 1)
    (i j : Fin r) (v : V) :
    kpRootPowerElement D c hA i j (kpPlaceIdeleInclusion v (-1)) = 1 := by
  obtain ⟨b, hb⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  let z := D.localEmbedding v (sectionMap (D.localCocycle v) (permutation r (F v) (Equiv.swap i j)))
  have hm : p ⁅z, b⁆ = kpCorootMatrix i j (kpPlaceIdeleInclusion v (-1)) := by
    apply kpAdelicGL_ext
    intro w
    rw [map_commutatorElement, map_commutatorElement, hb, eval_sign, eval_coroot, kpAdeleEval, eval_kpPlaceIdeleInclusion]
    by_cases hw : w = v
    · subst w
      rw [Pi.mulSingle_eq_same, kpAdelicGLEval_projection_localEmbedding_self]
      exact commutator_permutation_sign (F v) i j
    · rw [Pi.mulSingle_eq_of_ne hw, kpAdelicGLEval_projection_localEmbedding_of_ne D hw,
        commutatorElement_one_left, map_one, map_one]
  have hb₂ : p (b ^ 2) = 1 := by rw [map_pow, hb, sign_sq]
  have hc : p ⁅⁅z, b⁆, b⁆ = 1 := by
    rw [map_commutatorElement, hm, hb]
    exact diagonalMatrixUnits_commutatorElement _ _ _
  apply Subtype.ext
  change kpRootPowerLift D (kpSignMatrix K i)
    (kpCorootMatrix i j (kpPlaceIdeleInclusion v (-1))) = 1
  rw [← hb, ← hm, kpRootPowerLift_eq D hA]
  simpa only [show 2 * (2 - 1) / 2 = (1 : ℕ) by decide, pow_one] using
    commutator_sq_mul_commutator_eq_one
      (kpNumberFieldAdelicProjection_ker_le_center D (MonoidHom.mem_ker.mpr hb₂))
      (kpNumberFieldAdelicProjection_ker_le_center D (MonoidHom.mem_ker.mpr hc))
      (kpNumberFieldAdelicProjection_ker_pow D hA _ hc)

/-- The archimedean component of a root power Hecke character in degree two is trivial on `-1`.
At a real place, this is the even parity condition. -/
def KPRealRootPowerParityStatement : Prop :=
  ∀ (c : ℤ) (_ : ∀ a : A, a ^ 2 = 1) {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {i j : Fin r} {χ : HeckeCharacter K},
    IsKPRootPowerHeckeCharacter D c ω i j χ → ∀ v : InfinitePlace K,
      χ.onIdeles (infiniteIdeleInclusion K v (-1)) = 1

theorem kpRealRootPowerParity : KPRealRootPowerParityStatement D := by
  intro c hA ω i j χ hχ v
  have hv : infiniteIdeleInclusion K v (-1) =
      kpPlaceIdeleInclusion (.inr v) (-1 : (F (.inr v))ˣ) :=
    (kpPlaceIdeleInclusion_inr v (-1)).symm
  rw [hv, hχ.onIdeles_eq D c hA, kpRootPowerElement_placeSign_eq_one, map_one]

end Langlands.KazhdanPatterson
