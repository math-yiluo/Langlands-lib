import Langlands.LinearAlgebra.ModuleProductRingProjection

/-! # The factor of a product module over a product ring -/

noncomputable section

namespace Langlands.LinearAlgebra.ModuleProductRingProjection

open CategoryTheory ModuleCat
open scoped ChangeOfRings

universe u v

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)]
variable (M : (i : ι) → ModuleCat.{max u v} (R i)) (j : ι)

local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "prodModule" => ModuleCat.of A ((i : ι) → M i)
local notation "extended" => (extendScalars ev).obj prodModule

private def evalLinear : prodModule ⟶ (restrictScalars ev).obj (M j) :=
  ModuleCat.ofHom (X := prodModule) (Y := (restrictScalars ev).obj (M j))
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def toFactor : extended ⟶ M j :=
  (ExtendRestrictScalarsAdj.homEquiv ev).symm (evalLinear R M j)

omit [DecidableEq ι] in
private theorem toFactor_one_tmul (x : prodModule) :
    toFactor R M j ((1 : B) ⊗ₜ[A, ev] x) = x j := by
  have h := (ExtendRestrictScalarsAdj.homEquiv ev).apply_symm_apply (evalLinear R M j)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

private theorem single_smul_pi (b : B) (x : (i : ι) → M i) :
    (Pi.single j b : A) • x = Pi.single j (b • x j) := by
  funext i
  change (Pi.single j b : A) i • x i = _
  by_cases h : i = j
  · subst i
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne h, zero_smul]

private theorem tmul_single_smul (b : B) (x : prodModule) :
    ((1 : B) ⊗ₜ[A, ev] ((Pi.single j b : A) • x) : extended) = b ⊗ₜ[A, ev] x := by
  let : Algebra A B := (ev).toAlgebra
  calc
    (1 : B) ⊗ₜ[A, ev] ((Pi.single j b : A) • x) =
        ((Pi.single j b : A) • (1 : B)) ⊗ₜ[A, ev] x :=
      TensorProduct.tmul_smul (Pi.single j b) (1 : B) x
    _ = _ := by
      have h : (Pi.single j b : A) • (1 : B) = b := by
        change (Pi.single j b : A) j * 1 = b
        rw [Pi.single_eq_same, mul_one]
      exact congrArg (fun a : B => a ⊗ₜ[A, ev] x) h

private def fromFactor : M j ⟶ extended :=
  ModuleCat.ofHom (X := M j) (Y := extended)
    { toFun := fun x => (1 : B) ⊗ₜ[A, ev] (Pi.single j x : (i : ι) → M i)
      map_add' x y := by
        let : Algebra A B := (ev).toAlgebra
        change (1 : B) ⊗ₜ[A, ev] (Pi.single j (x + y) : (i : ι) → M i) =
          ((1 : B) ⊗ₜ[A, ev] (Pi.single j x : (i : ι) → M i)) +
            (1 : B) ⊗ₜ[A, ev] (Pi.single j y : (i : ι) → M i)
        rw [Pi.single_add]
        exact TensorProduct.tmul_add _ _ _
      map_smul' b x := by
        have h := single_smul_pi R M j b (Pi.single j x : (i : ι) → M i)
        rw [Pi.single_eq_same] at h
        change (1 : B) ⊗ₜ[A, ev] (Pi.single j (b • x) : (i : ι) → M i) =
          b • ((1 : B) ⊗ₜ[A, ev] (Pi.single j x : (i : ι) → M i) : extended)
        rw [← h, tmul_single_smul]
        simpa only [mul_one] using
          (ExtendScalars.smul_tmul ev (M := prodModule) b (1 : B) (Pi.single j x)).symm }

/-- Extending a product module along the evaluation homomorphism gives the
module at the selected factor. -/
def extendScalarsProductModuleIso : extended ≅ M j where
  hom := toFactor R M j
  inv := fromFactor R M j
  hom_inv_id := by
    apply ExtendScalars.hom_ext
    intro x
    change (1 : B) ⊗ₜ[A, ev]
        (Pi.single j (toFactor R M j ((1 : B) ⊗ₜ[A, ev] x)) : (i : ι) → M i) =
      (1 : B) ⊗ₜ[A, ev] x
    have h := single_smul_pi R M j (1 : B) x
    rw [one_smul] at h
    rw [toFactor_one_tmul, ← h, tmul_single_smul]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change toFactor R M j ((1 : B) ⊗ₜ[A, ev] (Pi.single j x : (i : ι) → M i)) = x
    rw [toFactor_one_tmul, Pi.single_eq_same]

/-- Under the comparison with the selected factor, a pure tensor with
coefficient one maps to the component of its input vector. -/
@[simp] theorem extendScalarsProductModuleIso_hom_one_tmul (x : prodModule) :
    (extendScalarsProductModuleIso R M j).hom ((1 : B) ⊗ₜ[A, ev] x) = x j :=
  toFactor_one_tmul R M j x

end Langlands.LinearAlgebra.ModuleProductRingProjection
