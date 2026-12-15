import Langlands.Shimura.PEL.HarrisKottwitzVirtualSectionNorm
import Langlands.Algebra.CentralSimple.UnitaryReducedNormRestriction
import Mathlib.RingTheory.Norm.Transitivity

/-! # Restriction of the section norm to a maximal subfield -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [CharZero L] [Algebra L K]
    {J F : Type} [Field J] [CharZero J] [Field F] [CharZero F]
    {M : Type} [Field M] [CharZero M] [Algebra K M] [Algebra L M] [IsScalarTower L K M]

open scoped TensorProduct
open CentralSimple

section Equivalence
variable [Algebra L F]
local notation "S" => F ⊗[L] K
local notation "T" => (F ⊗[L] K) ⊗[K] M
local instance : Algebra K S := Algebra.TensorProduct.rightAlgebra

variable (K) in
/-- Extend scalars to the chosen component in two steps. -/
def componentTower : F ⊗[L] M ≃ₐ[F] T :=
  let e : K ⊗[L] F ≃ₐ[K] S :=
    { (Algebra.TensorProduct.comm L K F).toRingEquiv with commutes' := fun _ => rfl }
  let g := Algebra.TensorProduct.congr e (AlgEquiv.refl : M ≃ₐ[K] M)
  { (UnitaryPoints.tensorEquiv L K M F).toRingEquiv.trans g.toRingEquiv with
    commutes' := fun _ => rfl }

omit [NumberField K] [IsTotallyComplex K] [CharZero L] [CharZero F] [CharZero M] in
@[simp] theorem componentTower_tmul (r : F) (m : M) :
    componentTower K (r ⊗ₜ[L] m) = (r ⊗ₜ[L] (1 : K)) ⊗ₜ[K] m := rfl

end Equivalence

local notation "RJ" => K ⊗[E] (E ⊗[ℚ] J)

variable [FiniteDimensional K M]

omit [IsScalarTower ℚ K A] [CharZero L] in
theorem sectionNorm_subfield (ι : J →+* F) (α : L →+* F) (ε : M →ₐ[K] A)
    (hdeg : Module.finrank K M = n) (x : J ⊗[ℚ] M) :
    sectionNorm D ι α (Algebra.TensorProduct.map (AlgHom.id ℚ J) ε.toRingHom.toRatAlgHom x) =
      componentNorm ι α x := by
  let := α.toAlgebra
  let := D.finite
  let := D.central
  let := D.simple
  have hn : Module.finrank K M = reducedDegree K A := by
    rw [hdeg, reducedDegree, D.dimension, pow_two, Nat.sqrt_eq]
  let S := F ⊗[L] K
  let : Algebra K S := Algebra.TensorProduct.rightAlgebra
  let f : RJ →ₐ[K] S :=
    { ((componentMap ι α).comp (harrisCenterScalarEquiv (E := E) (F := K) J).toAlgHom).toRingHom with
      commutes' := fun k => by
        change componentMap ι α (harrisCenterScalarEquiv (E := E) J
          (k ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (1 : J)))) = _
        rw [harrisCenterScalarEquiv_tmul, one_smul, componentMap_tmul, map_one]
        rfl }
  let u : M →ₐ[K] RJ ⊗[K] M := Algebra.TensorProduct.includeRight
  let v : M →ₐ[ℚ] RJ ⊗[K] M := u.restrictScalars ℚ
  let ψ : J ⊗[ℚ] M →ₐ[ℚ] RJ ⊗[K] M := Algebra.TensorProduct.lift
    ((algebraMap RJ (RJ ⊗[K] M)).comp ((Algebra.TensorProduct.includeRight (R := E)
      (A := K) (B := E ⊗[ℚ] J)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := E) (B := J)).toRingHom)).toRatAlgHom
    v (fun r m => by exact Algebra.commutes ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) (v m))
  have hψ (r : J) (m : M) : ψ (r ⊗ₜ[ℚ] m) =
      ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) ⊗ₜ[K] m := by
    change (((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) ⊗ₜ[K] (1 : M)) *
      ((1 : RJ) ⊗ₜ[K] m) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hε : harrisRelativeNorm D J (Algebra.TensorProduct.map (AlgHom.id ℚ J)
      ε.toRingHom.toRatAlgHom x) = Algebra.norm RJ (ψ x) := by
    rw [← reducedNorm_eq_field_norm_tensor K A ε hn]
    change reducedNorm K A RJ (UnitaryPoints.tensorEquiv E K A (E ⊗[ℚ] J)
      (harrisFixedFieldScalarEquiv (E := E) J _)) = _
    apply congrArg (reducedNorm K A RJ)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r m => rw [hψ]; rfl
  have ht : Algebra.TensorProduct.map f (AlgHom.id K M) (ψ x) =
      componentTower K (componentMap ι α x) := by
    clear hε
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r m =>
      rw [hψ, Algebra.TensorProduct.map_tmul, componentMap_tmul, componentTower_tmul]
      have hf : f ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r)) = ι r ⊗ₜ[L] (1 : K) := by
        change componentMap ι α (harrisCenterScalarEquiv (E := E) J
          ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] r))) = _
        rw [harrisCenterScalarEquiv_tmul, one_smul, componentMap_tmul]
      rw [hf]; rfl
  change Algebra.norm F (f (harrisRelativeNorm D J (Algebra.TensorProduct.map (AlgHom.id ℚ J)
      ε.toRingHom.toRatAlgHom x))) = Algebra.norm F (componentMap ι α x)
  rw [hε, ← norm_baseChange_naturality (Module.finBasis K M) f, Algebra.norm_norm, ht,
    Algebra.norm_eq_of_algEquiv]

end Langlands.Shimura.PEL.KottwitzPointCount
