import Langlands.Global.InfiniteAdelicComplexCoefficients
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Complexified scalar extension at the infinite places -/

noncomputable section

universe u

open NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Global.InfiniteAdelicGroupPoints

variable (F : Type u) [Field F] [NumberField F]

local notation "A∞" => InfiniteAdeleRing F
local notation "Place" => ArchimedeanGL.ComplexifiedPlace F

/-- The `F`-algebra of complex coefficients at a complexified infinite place.
The lift keeps the coefficient field in the universe of `F`. -/
@[instance_reducible]
def complexifiedPlaceAlgebra (v : Place) : Algebra F (ULift.{u} ℂ) :=
  letI := realAlgebra F
  (ULift.ringEquiv.symm.toRingHom.comp
    ((complexifiedAdeleEvaluation F v).toRingHom.comp (algebraMap F A∞))).toAlgebra

/-- Extension of a vector space to the coefficients of a complexified place,
viewed as a complex vector space. -/
abbrev ComplexifiedPlaceTensor (L : Type u) [AddCommGroup L] [Module F L] (v : Place) :=
  letI := complexifiedPlaceAlgebra F v
  RestrictScalars ℂ (ULift.{u} ℂ) (ULift.{u} ℂ ⊗[F] L)

private def baseChangeBasisCoordinates {R k A L ι : Type*}
    [CommRing R] [CommRing k] [CommRing A] [Algebra R A] [Algebra k A]
    [AddCommGroup L] [Module k L] [Finite ι] (b : Module.Basis ι k L) :
    RestrictScalars R A (A ⊗[k] L) ≃ₗ[R] (ι → A) :=
  { (b.baseChange A).equivFun.toEquiv with
    map_add' := fun x y => map_add (b.baseChange A).equivFun x y
    map_smul' := fun r x => by
      let xA := RestrictScalars.addEquiv R A (A ⊗[k] L) x
      change (b.baseChange A).equivFun (algebraMap R A r • xA) =
        r • (b.baseChange A).equivFun xA
      rw [map_smul]
      funext i
      exact (Algebra.smul_def r _).symm }

private theorem baseChangeBasisCoordinates_tmul {R k A L ι : Type*}
    [CommRing R] [CommRing k] [CommRing A] [Algebra R A] [Algebra k A]
    [AddCommGroup L] [Module k L] [Finite ι] (b : Module.Basis ι k L) (a : A) (x : L) (i : ι) :
    baseChangeBasisCoordinates (R := R) (A := A) b (a ⊗ₜ[k] x) i = b.repr x i • a := by
  change (b.baseChange A).equivFun (a ⊗ₜ[k] x) i = _
  rw [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]

variable (L : Type u) [AddCommGroup L] [Module F L] [FiniteDimensional F L]

/-- Complexification of an infinite-adele scalar extension decomposes as the product
of scalar extensions to the complexified places. -/
def complexifiedAdeleTensorCoordinates :
    letI := realAlgebra F
    ℂ ⊗[ℝ] RestrictScalars ℝ A∞ (A∞ ⊗[F] L) ≃ₗ[ℂ]
      (∀ v : Place, ComplexifiedPlaceTensor F L v) := by
  classical
  letI := realAlgebra F
  let b := Module.finBasis F L
  let ι := Fin (Module.finrank F L)
  let transpose : (ι → Place → ℂ) ≃ₗ[ℂ] (Place → ι → ℂ) :=
    { Equiv.piComm (fun (_ : ι) (_ : Place) => ℂ) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
      (baseChangeBasisCoordinates (R := ℝ) (A := A∞) b)).trans <|
    (TensorProduct.piRight ℝ ℂ ℂ (fun _ : ι => A∞)).trans <|
    (LinearEquiv.piCongrRight fun _ : ι => (complexifiedAdeleCoordinates F).toLinearEquiv).trans <|
    transpose.trans <|
    (LinearEquiv.piCongrRight fun _ : Place =>
      LinearEquiv.piCongrRight fun _ : ι => (ULift.moduleEquiv (R := ℂ) (M := ℂ)).symm).trans <|
    LinearEquiv.piCongrRight fun v : Place =>
      letI := complexifiedPlaceAlgebra F v
      (baseChangeBasisCoordinates (R := ℂ) (A := ULift.{u} ℂ) b).symm

@[simp]
theorem complexifiedAdeleTensorCoordinates_tmul (c : ℂ) (a : A∞) (x : L) (v : Place) :
    letI := realAlgebra F
    letI := complexifiedPlaceAlgebra F v
    complexifiedAdeleTensorCoordinates F L (c ⊗ₜ[ℝ] (a ⊗ₜ[F] x)) v =
      ULift.up (c * complexifiedAdeleEvaluation F v a) ⊗ₜ[F] x := by
  let := realAlgebra F
  let := complexifiedPlaceAlgebra F v
  let b := Module.finBasis F L
  apply (baseChangeBasisCoordinates (R := ℂ) (A := ULift.{u} ℂ) b).injective
  funext i
  apply ULift.down_injective
  have h (y : F) :
      (algebraMap F (ULift.{u} ℂ) y).down =
        complexifiedAdeleEvaluation F v (algebraMap F A∞ y) := rfl
  change ((baseChangeBasisCoordinates (R := ℂ) (A := ULift.{u} ℂ) b)
      ((baseChangeBasisCoordinates (R := ℂ) (A := ULift.{u} ℂ) b).symm _) i).down = _
  rw [LinearEquiv.apply_symm_apply]
  change complexifiedAdeleCoordinates F
    (c ⊗ₜ[ℝ] baseChangeBasisCoordinates (R := ℝ) (A := A∞) b (a ⊗ₜ[F] x) i) v = _
  rw [baseChangeBasisCoordinates_tmul, complexifiedAdeleCoordinates_tmul,
    baseChangeBasisCoordinates_tmul, Algebra.smul_def (b.repr x i) a,
    Algebra.smul_def (b.repr x i) (ULift.up (c * complexifiedAdeleEvaluation F v a)), map_mul]
  change _ = (algebraMap F (ULift.{u} ℂ) (b.repr x i)).down *
    (c * complexifiedAdeleEvaluation F v a)
  rw [h, mul_left_comm]

section Naturality

variable {R k A M N : Type*} [CommRing R] [CommRing k] [CommRing A]
  [Algebra R A] [Algebra k A] [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]

/-- Scalar extension of a linear map, viewed over a second scalar ring acting
through the coefficient algebra. -/
def restrictedBaseChange (f : M →ₗ[k] N) :
    RestrictScalars R A (A ⊗[k] M) →ₗ[R] RestrictScalars R A (A ⊗[k] N) where
  toFun := f.baseChange A
  map_add' := map_add (f.baseChange A)
  map_smul' r x := (f.baseChange A).map_smul (algebraMap R A r)
    (RestrictScalars.addEquiv R A (A ⊗[k] M) x)

@[simp]
theorem restrictedBaseChange_tmul (f : M →ₗ[k] N) (a : A) (x : M) :
    restrictedBaseChange (R := R) (A := A) f (a ⊗ₜ[k] x) = a ⊗ₜ[k] f x :=
  rfl

variable {L N' : Type u} [AddCommGroup L] [Module F L] [FiniteDimensional F L]
  [AddCommGroup N'] [Module F N'] [FiniteDimensional F N']

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate equivalences intertwine scalar extension of an `F`-linear map
with scalar extension at each complexified place. -/
theorem complexifiedAdeleTensorCoordinates_natural (f : L →ₗ[F] N') (v : Place) :
    letI := realAlgebra F
    letI := complexifiedPlaceAlgebra F v
    ∀ x : ℂ ⊗[ℝ] RestrictScalars ℝ A∞ (A∞ ⊗[F] L),
      complexifiedAdeleTensorCoordinates F N'
          ((restrictedBaseChange (R := ℝ) (A := A∞) f).baseChange ℂ x) v =
        restrictedBaseChange (R := ℂ) (A := ULift.{u} ℂ) f
          (complexifiedAdeleTensorCoordinates F L x v) := by
  let := realAlgebra F
  let := complexifiedPlaceAlgebra F v
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Pi.add_apply, hx, hy]
    | tmul a x =>
      simp only [restrictedBaseChange_tmul, complexifiedAdeleTensorCoordinates_tmul]

end Naturality

section Lie

variable {L : Type u} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

set_option backward.isDefEq.respectTransparency false in
/-- Each coordinate of `complexifiedAdeleTensorCoordinates` preserves the Lie bracket
induced by scalar extension. -/
theorem complexifiedAdeleTensorCoordinates_lie (v : Place) :
    letI := realAlgebra F
    letI : LieRing (ℂ ⊗[ℝ] RestrictScalars ℝ A∞ (A∞ ⊗[F] L)) := inferInstance
    ∀ x y : ℂ ⊗[ℝ] RestrictScalars ℝ A∞ (A∞ ⊗[F] L),
      complexifiedAdeleTensorCoordinates F L ⁅x, y⁆ v =
        ⁅complexifiedAdeleTensorCoordinates F L x v,
          complexifiedAdeleTensorCoordinates F L y v⁆ := by
  let := realAlgebra F
  let : LieRing (ℂ ⊗[ℝ] RestrictScalars ℝ A∞ (A∞ ⊗[F] L)) := inferInstance
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp [add_lie, h₁, h₂]
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp [lie_add, h₁, h₂]
    | tmul d y =>
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul] at h₁ h₂
        simp only [TensorProduct.tmul_add, LieAlgebra.ExtendScalars.bracket_tmul, add_lie,
          map_add, Pi.add_apply, h₁, h₂]
      | tmul a x =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ =>
          simp only [LieAlgebra.ExtendScalars.bracket_tmul] at h₁ h₂
          simp only [TensorProduct.tmul_add, LieAlgebra.ExtendScalars.bracket_tmul, lie_add,
            map_add, Pi.add_apply, h₁, h₂]
        | tmul b y =>
          let := complexifiedPlaceAlgebra F v
          have hleft :
              ⁅(a ⊗ₜ[F] x : RestrictScalars ℝ A∞ (A∞ ⊗[F] L)), b ⊗ₜ[F] y⁆ =
                (a * b) ⊗ₜ[F] ⁅x, y⁆ := rfl
          let e := complexifiedAdeleEvaluation F v
          have hright :
              ⁅(ULift.up (c * e a) ⊗ₜ[F] x : ComplexifiedPlaceTensor F L v),
                ULift.up (d * e b) ⊗ₜ[F] y⁆ =
                ULift.up ((c * e a) * (d * e b)) ⊗ₜ[F] ⁅x, y⁆ := rfl
          rw [LieAlgebra.ExtendScalars.bracket_tmul, hleft,
            complexifiedAdeleTensorCoordinates_tmul, complexifiedAdeleTensorCoordinates_tmul,
            complexifiedAdeleTensorCoordinates_tmul]
          change ULift.up ((c * d) * e (a * b)) ⊗ₜ[F] ⁅x, y⁆ = _
          rw [hright]
          have hmul : (c * d) * complexifiedAdeleEvaluation F v (a * b) =
              (c * complexifiedAdeleEvaluation F v a) *
                (d * complexifiedAdeleEvaluation F v b) := by
            rw [map_mul, mul_mul_mul_comm]
          exact congrArg (fun z : ℂ => (ULift.up z : ULift.{u} ℂ) ⊗ₜ[F] ⁅x, y⁆) hmul

end Lie

end Langlands.Global.InfiniteAdelicGroupPoints
