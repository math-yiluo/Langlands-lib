import Langlands.Algebra.HarishChandra.AdjointSymmetrization
import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.HarishChandra.CartanPBWSymbol
import Langlands.Algebra.HarishChandra.CartanPolynomialTranslation
import Langlands.Algebra.HarishChandra.CenterBorelInjectivityProof

/-! # The shifted projection from the enveloping center to Cartan polynomials -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.SymmetricGrading

namespace Langlands.Algebra.HarishChandra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U
local notation "S" => SymmetricAlgebra ℂ H

variable (hC : IsSplitCartan H) (hX : IsRealRegular H X)
  (A : SortedWeightBasis H X) (B : WeightBasis H)

include hC in
private theorem sub_eval_shiftedProjection_mem (Λ : H →ₗ[ℂ] ℂ) (z : Z) :
    (z : U) - algebraMap ℂ U
      (SymmetricAlgebra.lift Λ (symmetricTranslate (B.rho X) (A.cartanPBWProjection z))) ∈
        vermaIdeal H X (Λ + B.rho X) := by
  rw [lift_symmetricTranslate]
  exact A.sub_eval_cartanPBWProjection_mem_vermaIdeal hC.isLieAbelian _ _
    (fun h => commutatorMap_eq_zero_of_mem_center z.property (h : L))

private theorem sub_algebraMap_mul_mem_vermaIdeal (lam : H →ₗ[ℂ] ℂ)
    {u v : U} {s t : ℂ} (hu : u - algebraMap ℂ U s ∈ vermaIdeal H X lam)
    (hv : v - algebraMap ℂ U t ∈ vermaIdeal H X lam) :
    u * v - algebraMap ℂ U (s * t) ∈ vermaIdeal H X lam := by
  have h := (vermaIdeal H X lam).add_mem (vermaIdeal_mul_mem X lam hu v)
    (vermaIdeal_mul_mem X lam hv (algebraMap ℂ U s))
  rw [sub_mul, sub_mul, Algebra.commutes s v, ← Algebra.commutes s (algebraMap ℂ U t),
    ← map_mul] at h
  convert h using 1
  abel

variable [FiniteDimensional ℂ L]

include hC hX in
/-- Shift the Cartan PBW projection on the center so that evaluation at `Λ` gives the scalar
for the mirror Verma right ideal with parameter `Λ + ρ`. -/
def shiftedCenterProjection : Z →ₐ[ℂ] S where
  toFun z := symmetricTranslate (B.rho X) (A.cartanPBWProjection z)
  map_zero' := by simp
  map_add' z z' := by simp
  map_one' := by
    apply symmetricPolynomial_ext
    intro Λ
    rw [map_one]
    exact eq_of_sub_mem_vermaIdeal hC hX (Λ + B.rho X) 1
      (sub_eval_shiftedProjection_mem hC A B Λ 1) (by simp)
  map_mul' z z' := by
    apply symmetricPolynomial_ext
    intro Λ
    rw [map_mul]
    refine eq_of_sub_mem_vermaIdeal hC hX (Λ + B.rho X) ((z : U) * (z' : U))
      (sub_eval_shiftedProjection_mem hC A B Λ (z * z')) ?_
    exact sub_algebraMap_mul_mem_vermaIdeal (Λ + B.rho X)
      (sub_eval_shiftedProjection_mem hC A B Λ z) (sub_eval_shiftedProjection_mem hC A B Λ z')
  commutes' r := by
    apply symmetricPolynomial_ext
    intro Λ
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact eq_of_sub_mem_vermaIdeal hC hX (Λ + B.rho X) (algebraMap ℂ U r)
      (sub_eval_shiftedProjection_mem hC A B Λ (algebraMap ℂ Z r)) (by simp)

theorem sub_eval_shiftedCenterProjection_mem_vermaIdeal (Λ : H →ₗ[ℂ] ℂ) (z : Z) :
    (z : U) - algebraMap ℂ U (SymmetricAlgebra.lift Λ (shiftedCenterProjection hC hX A B z)) ∈
      vermaIdeal H X (Λ + B.rho X) :=
  sub_eval_shiftedProjection_mem hC A B Λ z

/-- The shifted center polynomial is independent of the chamber and of the choice of sorted PBW
basis used for the projection. -/
theorem shiftedCenterProjection_eq_of_chamber {X' : H} (hX' : IsRealRegular H X')
    (A' : SortedWeightBasis H X') (z : Z) :
    shiftedCenterProjection hC hX A B z = shiftedCenterProjection hC hX' A' B z := by
  apply symmetricPolynomial_ext
  intro Λ
  exact eq_of_sub_mem_vermaIdeal hC hX' _ _
    (B.sub_mem_vermaIdeal_rho hC hX hX' Λ z.property
      (sub_eval_shiftedCenterProjection_mem_vermaIdeal hC hX A B Λ z))
    (sub_eval_shiftedCenterProjection_mem_vermaIdeal hC hX' A' B Λ z)

/-- A central element with zero shifted polynomial is zero. -/
theorem shiftedCenterProjection_injective : Function.Injective (shiftedCenterProjection hC hX A B) := by
  intro z y h
  have hzy : shiftedCenterProjection hC hX A B (z - y) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply centerBorelInjectivity L H hC X hX _ (z - y).property
  apply mem_generatorRightIdeal_of_forall_mem_vermaIdeal hC hX _
    (fun t => commutatorMap_eq_zero_of_mem_center (z - y).property (t : L))
  intro lam
  have hs := sub_eval_shiftedCenterProjection_mem_vermaIdeal hC hX A B (lam - B.rho X) (z - y)
  rwa [hzy, map_zero, map_zero, sub_zero, sub_add_cancel] at hs

theorem shiftedCenterProjection_mem_symmetricDegreeFiltration {d : ℕ} {z : Z}
    (hz : (z : U) ∈ degreeFiltration ℂ L d) :
    shiftedCenterProjection hC hX A B z ∈ symmetricDegreeFiltration ℂ H d :=
  symmetricTranslate_mem_symmetricDegreeFiltration (B.rho X)
    (A.cartanPBWProjection_mem_symmetricDegreeFiltration hz)

/-- The leading term of the shifted polynomial of a homogeneous adjoint invariant is its
Cartan restriction. -/
theorem component_shiftedCenterProjection_centralSymmetrization {d : ℕ}
    {p : SymmetricAlgebra ℂ L} (hp : p ∈ homogeneousSpan ℂ L d)
    (ha : ∀ x : L, SymmetricDerivation.induced (LieAlgebra.ad ℂ L x) p = 0) :
    component ℂ H d (shiftedCenterProjection hC hX A B (centralSymmetrization p ha)) =
      A.cartanSymmetricRestriction p := by
  let u := symmetricAlgebraSymmetrize ℂ L p
  have hu : u ∈ degreeFiltration ℂ L d :=
    symmetricAlgebraSymmetrize_mem_degreeFiltration ℂ L
      (homogeneousSpan_le_symmetricDegreeFiltration ℂ L d hp)
  change component ℂ H d (symmetricTranslate (B.rho X) (A.cartanPBWProjection u)) = _
  rw [component_symmetricTranslate_of_le _ (A.cartanPBWProjection_mem_symmetricDegreeFiltration hu) le_rfl]
  exact A.component_cartanPBWProjection_symmetrize hp

end Langlands.Algebra.HarishChandra
