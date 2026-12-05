import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Definite coordinates of the Harris unitary group

The complementary group consists of tuples with identity at the distinguished
place. Evaluation at the other places gives the product of the definite groups.
-/

noncomputable section

open Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

set_option hygiene false in
local notation "B" => Matrix (Fin n) (Fin n) ℂ
set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary
set_option hygiene false in
local notation "J" => {i : I // i ≠ d}

private def harrisCompactUnitEval (i : I) : (I → B)ˣ →* ComplexGroup n :=
  Units.map
    { toFun := fun x _ => x i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

private theorem harrisCompactInvolution_eval (i : J) (x : I → B) (j : Unit) :
    compactInvolution n (fun _ => x i) j = harrisArchimedeanInvolution n I d x i := by
  change signatureAdjoint n n (x i) = signatureAdjoint n (if (i : I) = d then n - 1 else n) (x i)
  rw [ite_eq_right i.property]

private def harrisCompactEval (c : Kc) (i : J) : D :=
  let u := ((c : G₀) : (I → B)ˣ)
  ⟨harrisCompactUnitEval (i : I) u, by
    rw [AlgebraInvolution.mem_unitary_iff]
    funext j
    have hc := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp (c : G₀).property) (i : I)
    change (u : I → B) i * compactInvolution n (fun _ => (u : I → B) i) j = 1
    rwa [harrisCompactInvolution_eval i (u : I → B) j]⟩

private def harrisInsertIdentity (x : J → B) (i : I) : B :=
  if hi : i ≠ d then x ⟨i, hi⟩ else 1

private def harrisCompactAssembleUnits (c : J → D) : (I → B)ˣ where
  val := harrisInsertIdentity (fun i => (c i : ComplexGroup n).val ())
  inv := harrisInsertIdentity (fun i => (c i : ComplexGroup n).inv ())
  val_inv := by
    funext i
    by_cases hi : i ≠ d
    · simpa only [Pi.mul_apply, Pi.one_apply, harrisInsertIdentity, dite_eq_left hi] using
        congrFun (c ⟨i, hi⟩ : ComplexGroup n).val_inv ()
    · simp only [Pi.mul_apply, Pi.one_apply, harrisInsertIdentity, dite_eq_right hi, mul_one]
  inv_val := by
    funext i
    by_cases hi : i ≠ d
    · simpa only [Pi.mul_apply, Pi.one_apply, harrisInsertIdentity, dite_eq_left hi] using
        congrFun (c ⟨i, hi⟩ : ComplexGroup n).inv_val ()
    · simp only [Pi.mul_apply, Pi.one_apply, harrisInsertIdentity, dite_eq_right hi, mul_one]

private theorem harrisCompactAssembleUnits_unitary (c : J → D) :
    harrisCompactAssembleUnits c ∈ G₀ := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext i
  let x := (harrisCompactAssembleUnits c : I → B)
  change x i * harrisArchimedeanInvolution n I d x i = 1
  by_cases hi : i ≠ d
  · let j : J := ⟨i, hi⟩
    have hx : x i = (c j : ComplexGroup n).val () := dite_eq_left hi
    rw [← harrisCompactInvolution_eval j x ()]
    have hc := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp (c j).property) ()
    change x i * signatureAdjoint n n (x i) = 1
    rw [hx]
    exact hc
  · have hx : x i = 1 := dite_eq_right hi
    change x i * signatureAdjoint n (if i = d then n - 1 else n) (x i) = 1
    rw [hx, AlgebraInvolution.apply_one, mul_one]

private def harrisCompactAssemble (c : J → D) : Kc :=
  ⟨⟨harrisCompactAssembleUnits c, harrisCompactAssembleUnits_unitary c⟩,
    mem_harrisFactorComplement_iff.mpr (dite_eq_right (not_ne_iff.mpr rfl))⟩

private theorem continuous_harrisCompactEval : Continuous (harrisCompactEval (n := n) (d := d)) := by
  apply continuous_pi
  intro i
  refine continuous_induced_rng.2 (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact continuous_pi fun _ => (continuous_apply (i : I)).comp
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  · exact continuous_pi fun _ => (continuous_apply (i : I)).comp
      (Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_subtype_val))

private theorem continuous_harrisCompactAssemble :
    Continuous (harrisCompactAssemble (n := n) (d := d)) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (Units.continuous_iff.mpr ⟨?_, ?_⟩))
  · refine continuous_pi fun i => ?_
    change Continuous fun c : J → D => harrisInsertIdentity (fun j => (c j : ComplexGroup n).val ()) i
    by_cases hi : i ≠ d
    · simp only [harrisInsertIdentity, dite_eq_left hi]
      exact (continuous_apply ()).comp
        (Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply (⟨i, hi⟩ : J))))
    · simpa only [harrisInsertIdentity, dite_eq_right hi] using continuous_const
  · refine continuous_pi fun i => ?_
    change Continuous fun c : J → D => harrisInsertIdentity (fun j => (c j : ComplexGroup n).inv ()) i
    by_cases hi : i ≠ d
    · simp only [harrisInsertIdentity, dite_eq_left hi]
      exact (continuous_apply ()).comp
        (Units.continuous_coe_inv.comp (continuous_subtype_val.comp (continuous_apply (⟨i, hi⟩ : J))))
    · simpa only [harrisInsertIdentity, dite_eq_right hi] using continuous_const

/-- Evaluation away from the distinguished index identifies the complement with the
product of the definite unitary groups. -/
def harrisCompactCoordinates : Kc ≃ₜ* (J → D) where
  toFun := harrisCompactEval
  invFun := harrisCompactAssemble
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    funext i
    let x := (((c : G₀) : (I → B)ˣ) : I → B)
    change (if hi : i ≠ d then x i else 1) = x i
    by_cases hi : i ≠ d
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi, not_ne_iff.mp hi]
      exact (mem_harrisFactorComplement_iff.mp c.property).symm
  right_inv c := by
    funext i
    apply Subtype.ext
    apply Units.ext
    funext j
    change harrisInsertIdentity (fun k => (c k : ComplexGroup n).val ()) i = (c i : ComplexGroup n).val j
    cases j
    exact dite_eq_left i.property
  map_mul' a b := by
    funext i
    apply Subtype.ext
    exact map_mul (harrisCompactUnitEval (n := n) (i : I)) (a : (I → B)ˣ) (b : (I → B)ˣ)
  continuous_toFun := continuous_harrisCompactEval
  continuous_invFun := continuous_harrisCompactAssemble

@[simp]
theorem harrisCompactCoordinates_matrix (c : Kc) (i : J) :
    ((harrisCompactCoordinates c i : ComplexGroup n) : MatrixAlgebra n) () =
      (((c : G₀) : (I → B)ˣ) : I → B) i := rfl

end Langlands.Shimura
