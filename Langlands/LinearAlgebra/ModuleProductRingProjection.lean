import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.GroupWithZero.Pi

/-! # Scalar extension along the projection to a factor of a product ring -/

noncomputable section

namespace Langlands.LinearAlgebra.ModuleProductRingProjection

open CategoryTheory ModuleCat
open scoped ChangeOfRings

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ι : Type v} [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)] (j : ι)

set_option quotPrecheck false in
local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "Ext" => ModuleCat.extendScalars ev
local notation "Coext" => ModuleCat.coextendScalars ev
local notation "Res" => ModuleCat.restrictScalars ev

private def singleLinear :
    (Res).obj (ModuleCat.of B B) →ₗ[A] A where
  toFun := Pi.single j
  map_add' x y := Pi.single_add j x y
  map_smul' r x := by
    change B at x
    change Pi.single j (r j * x) = r * Pi.single j x
    exact Pi.single_mul_right x

private def tensorToHom (M : ModuleCat.{max u v} A) : (Ext).obj M ⟶ (Coext).obj M :=
  (ExtendRestrictScalarsAdj.homEquiv ev).symm <|
    ModuleCat.ofHom (X := M) (Y := (Res).obj ((Coext).obj M))
    { toFun := fun m => (CoextendScalars.equiv ev M).symm ((singleLinear R j).smulRight m)
      map_add' := fun x y => (CoextendScalars.equiv ev M).injective <|
        LinearMap.ext fun s => smul_add (Pi.single j (s : B)) x y
      map_smul' := fun r m => (CoextendScalars.equiv ev M).injective <|
        LinearMap.ext fun s => by
          change B at s
          change Pi.single j s • (r • m) = Pi.single j (s * r j) • m
          rw [smul_smul, Pi.single_mul_left] }

private theorem tensorToHom_tmul (M : ModuleCat.{max u v} A) (a b : B) (m : M) :
    (tensorToHom R j M (a ⊗ₜ[A, ev] m)) b = Pi.single j (b * a) • m := rfl

private theorem hom_eq_single_smul (M : ModuleCat.{max u v} A) (g : (Coext).obj M) (b : B) :
    g b = Pi.single j b • g (1 : B) := by
  have hg := (CoextendScalars.equiv ev M g).map_smul (Pi.single j b) (1 : B)
  change g (Pi.single j b j * 1) = _ at hg
  simpa only [Pi.single_eq_same, mul_one] using hg

private theorem tmul_single_smul (M : ModuleCat.{max u v} A) (b : B) (m : M) :
    ((1 : B) ⊗ₜ[A, ev] (Pi.single j b • m) : (Ext).obj M) = b ⊗ₜ[A, ev] m := by
  let : Algebra A B := (ev).toAlgebra
  calc
    (1 : B) ⊗ₜ[A, ev] (Pi.single j b • m) =
        (Pi.single j b • (1 : B)) ⊗ₜ[A, ev] m :=
      TensorProduct.tmul_smul (Pi.single j b) (1 : B) m
    _ = _ := by
      have h : Pi.single j b • (1 : B) = b := by
        change Pi.single j b j * 1 = b
        rw [Pi.single_eq_same, mul_one]
      rw [h]

private def homToTensor (M : ModuleCat.{max u v} A) : (Coext).obj M ⟶ (Ext).obj M :=
  ModuleCat.ofHom
    { toFun := fun g => (1 : B) ⊗ₜ[A, ev] g (1 : B)
      map_add' g h := TensorProduct.tmul_add _ _ _
      map_smul' b g := by
        change ((1 : B) ⊗ₜ[A, ev] g (1 * b) : (Ext).obj M) = (b * 1) ⊗ₜ[A, ev] g (1 : B)
        rw [one_mul, mul_one]
        exact (congrArg (fun m : M => ((1 : B) ⊗ₜ[A, ev] m : (Ext).obj M))
          (hom_eq_single_smul R j M g b)).trans (tmul_single_smul R j M b (g (1 : B))) }

/-- Tensor extension along a product-ring projection is naturally isomorphic
to coextension along the same projection. On simple tensors the comparison
sends `a ⊗ m` to the map `b ↦ Pi.single j (b * a) • m`. -/
def extendScalarsIsoCoextendScalars :
    ModuleCat.extendScalars.{max u v, u, max u v} ev ≅
      ModuleCat.coextendScalars.{max u v, u, max u v} ev :=
  NatIso.ofComponents (fun M =>
    { hom := tensorToHom R j M
      inv := homToTensor R j M
      hom_inv_id := by
        apply ExtendScalars.hom_ext
        intro m
        change (1 : B) ⊗ₜ[A, ev] (tensorToHom R j M ((1 : B) ⊗ₜ[A, ev] m) (1 : B)) =
          (1 : B) ⊗ₜ[A, ev] m
        rw [tensorToHom_tmul, one_mul, tmul_single_smul]
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        apply (CoextendScalars.equiv ev M).injective
        ext b
        change tensorToHom R j M ((1 : B) ⊗ₜ[A, ev] g (1 : B)) b = g b
        rw [tensorToHom_tmul, mul_one, hom_eq_single_smul R j M g b] }) (by
    intro M N f
    apply ExtendScalars.hom_ext
    intro m
    apply (CoextendScalars.equiv ev N).injective
    ext b
    change tensorToHom R j N ((1 : B) ⊗ₜ[A, ev] f m) b =
      f (tensorToHom R j M ((1 : B) ⊗ₜ[A, ev] m) b)
    rw [tensorToHom_tmul, tensorToHom_tmul, map_smul])

/-- Restriction along a product-ring projection is left adjoint to tensor
extension along that projection. -/
def restrictScalarsAdjExtendScalars :
    ModuleCat.restrictScalars.{max u v, max u v, u} ev ⊣
      ModuleCat.extendScalars.{max u v, u, max u v} ev :=
  (ModuleCat.restrictCoextendScalarsAdj ev).ofNatIsoRight
    (extendScalarsIsoCoextendScalars R j).symm

end Langlands.LinearAlgebra.ModuleProductRingProjection
