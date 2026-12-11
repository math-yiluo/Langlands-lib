import Langlands.Algebra.HarishChandra.CartanProjectionWeyl
import Langlands.Algebra.HarishChandra.CenterBorelInjectivityProof
import Langlands.Algebra.HarishChandra.InvariantPolynomialFinite
import Langlands.Algebra.HarishChandra.ParabolicIndependence

/-! # The injective shifted Harish-Chandra homomorphism -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.UniversalEnveloping

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U
local notation "S" => SymmetricAlgebra ℂ H

omit [FiniteDimensional ℂ L] in
theorem WeightBasis.exists_isRealRegular (B : WeightBasis H) : ∃ X : H, IsRealRegular H X := by
  obtain ⟨X, hX⟩ := B.exists_regular_levi 0
  exact ⟨X, (B.isRealRegular_iff X).mpr fun i hi => hX i hi (map_zero _)⟩

variable (hC : IsSplitCartan H) (hX : IsRealRegular H X)
  (B : SortedWeightBasis H X) (C : WeightBasis H)

include hC hX in
theorem sub_eval_shiftedProjection_mem_of_regular (D : WeightBasis H) {Y : H}
    (hY : IsRealRegular H Y) (Λ : H →ₗ[ℂ] ℂ) (z : Z) :
    z.val - algebraMap ℂ U (SymmetricAlgebra.lift Λ (B.shiftedProjection (C.rho X) z.val)) ∈
      vermaIdeal H Y (Λ + D.rho Y) := by
  rw [← C.rho_eq D Y]
  exact C.sub_mem_vermaIdeal_rho hC hX hY Λ z.2
    (B.sub_eval_shiftedProjection_mem hC (C.rho X) Λ z)

include hC hX in
/-- The shifted projection restricts to an algebra map on the enveloping
center. Multiplication follows from uniqueness of each scalar congruence. -/
def shiftedCenterMap : Z →ₐ[ℂ] S := by
  let g := B.shiftedProjection (C.rho X)
  have h1 : g 1 = 1 := by
    change B.shiftedProjection (C.rho X) (1 : U) = 1
    rw [← orderedPBWMonomial_zero B.b, B.shiftedProjection_monomial]
    simp
  refine
    { toFun := fun z => g z.val
      map_one' := h1
      map_zero' := map_zero g
      map_add' := fun z z' => map_add g z.val z'.val
      commutes' := fun r => by
        change g (algebraMap ℂ U r) = algebraMap ℂ S r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, ← Algebra.algebraMap_eq_smul_one]
      map_mul' := fun z z' => ?_ }
  · apply symmetricAlgebra_eval_ext
    intro Λ
    rw [map_mul]
    let a := SymmetricAlgebra.lift Λ (g z.val)
    let b := SymmetricAlgebra.lift Λ (g z'.val)
    let R := vermaIdeal H X (Λ + C.rho X)
    have hz : z.val - algebraMap ℂ U a ∈ R :=
      B.sub_eval_shiftedProjection_mem hC _ Λ z
    have hz' : z'.val - algebraMap ℂ U b ∈ R :=
      B.sub_eval_shiftedProjection_mem hC _ Λ z'
    have hprod : (z * z').val - algebraMap ℂ U (a * b) ∈ R := by
      have h := R.add_mem (vermaIdeal_mul_mem _ _ hz z'.val) (R.smul_mem a hz')
      change z.val * z'.val - algebraMap ℂ U (a * b) ∈ R
      rw [map_mul]
      convert h using 1
      rw [Algebra.smul_def, sub_mul, mul_sub]
      abel
    exact eq_of_sub_mem_vermaIdeal hC hX _ _ (B.sub_eval_shiftedProjection_mem hC _ Λ (z * z')) hprod

@[simp]
theorem shiftedCenterMap_apply (z : Z) :
    shiftedCenterMap hC hX B C z = B.shiftedProjection (C.rho X) z.val := rfl

include hC hX in
/-- The Harish-Chandra homomorphism with range in the Weyl-invariant
polynomials on the Cartan dual. -/
def harishChandraMap : Z →ₐ[ℂ] reflectionInvariantSubalgebra H :=
  (shiftedCenterMap hC hX B C).codRestrict (reflectionInvariantSubalgebra H) fun z =>
    invariant_of_shiftedVermaCongruence hC C hX z _
      (fun Λ => B.sub_eval_shiftedProjection_mem hC _ Λ z)

@[simp]
theorem harishChandraMap_apply (z : Z) :
    (harishChandraMap hC hX B C z).val = B.shiftedProjection (C.rho X) z.val := rfl

/-- A central element with zero Harish-Chandra projection lies in the
positive-root right ideal, whose intersection with the center is zero. -/
theorem harishChandraMap_injective : Function.Injective (harishChandraMap hC hX B C) := by
  intro z z' heq
  let d := z - z'
  have hd : harishChandraMap hC hX B C d = 0 := by
    change harishChandraMap hC hX B C (z - z') = 0
    rw [map_sub, heq, sub_self]
  have hq : B.shiftedProjection (C.rho X) d.val = 0 := congrArg Subtype.val hd
  have hmem := mem_generatorRightIdeal_of_forall_mem_vermaIdeal hC hX d.val
    (fun h => commutatorMap_eq_zero_of_mem_center d.2 (h : L)) (fun lam => by
      have hv := B.sub_eval_shiftedProjection_mem hC (C.rho X) (lam - C.rho X) d
      simpa only [hq, map_zero, sub_zero, sub_add_cancel] using hv)
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact centerBorelInjectivity L H hC X hX d.val d.2 hmem

end Langlands.Algebra.HarishChandra
