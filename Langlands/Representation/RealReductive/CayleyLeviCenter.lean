import Langlands.Representation.RealReductive.CayleyLeviClasses
import Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne
import Langlands.Representation.RealReductive.InductionExtension
import Langlands.Representation.RealReductive.LeviWeylDiscriminant

/-! # The coroot sign in the center of the norm-one Levi -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup
open private includeRight_injective instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof
open private adjoint_exp_smul_eq_self from Langlands.Representation.RealReductive.AdjointFixedSpaceNearOne
open private compactDirection_lie from Langlands.Representation.RealReductive.RealCartanRootReflection

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)

local notation "H" => (P.coroot : R.lieAlgebra)
local notation "S" => (P.positive + R.daggerLie P.positive)
local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "J" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (j : A →ₐ[ℝ] B)))
local notation "Xrot" => ((Real.pi / 2 : ℂ) • P.rotationGenerator)
local notation "w" => P.reflectionRepresentative
local notation "c" => P.corootSign

theorem adjoint_corootSign_coroot : R.adjoint c H = H := by
  have he : R.adjoint w H = -H := by
    rw [P.adjoint_reflectionRepresentative, P.coroot_value]
    norm_num [two_smul]
  rw [corootSign, sq, map_mul, LinearEquiv.mul_apply, he, map_neg, he, neg_neg]

private theorem adjoint_corootSign_sum : R.adjoint c S = S := by
  have hd : R.adjoint c P.compactDirection = P.compactDirection := by
    rw [P.corootSign_eq_exp]
    exact adjoint_exp_smul_eq_self R _ _ (lie_self _) _
  have he := R.adjoint_lie c P.compactDirection H
  rw [hd, P.adjoint_corootSign_coroot, compactDirection_lie P, P.coroot_value, map_smul] at he
  exact (smul_right_injective _ (show -(2 : ℝ) ≠ 0 by norm_num)) he

private theorem commute_complexExp_tmul {g : G} {X : R.lieAlgebra}
    (hg : R.adjoint g X = X) (z : ℂ) :
    Commute (J (R.toUnits g)) (R.complexExp (z ⊗ₜ[ℝ] X)) := by
  have hc := (R.adjoint_eq_self_iff_commute g X).mp hg
  apply Units.ext
  simp only [Units.val_mul, complexExp, coe_expUnit, R.complexLieToAmbient_tmul]
  change Commute (j (R.toUnits g : A)) (NormedSpace.exp (z ⊗ₜ[ℝ] (X : A)))
  apply Commute.exp_right
  change Commute ((1 : ℂ) ⊗ₜ[ℝ] (R.toUnits g : A)) (z ⊗ₜ[ℝ] (X : A))
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, hc.eq, one_mul, mul_one]

/-- The real compact half-period is the imaginary half-period on the split coroot. -/
theorem corootSign_eq_complexExp :
    J (R.toUnits c) = R.complexExp (((Real.pi : ℂ) * Complex.I) ⊗ₜ[ℝ] H) := by
  have he : expAd R.complexLieAlgebra Xrot ((1 : ℂ) ⊗ₜ[ℝ] H) =
      (-Complex.I) ⊗ₜ[ℝ] P.compactDirection := by
    rw [P.expAd_quarterTurn_apply, P.coroot_value]
    norm_num
  have hr := R.complexExp_expAd Xrot (((Real.pi : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] H))
  rw [map_smul, he, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
    smul_eq_mul, mul_one, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one,
    show (Real.pi : ℂ) ⊗ₜ[ℝ] P.compactDirection = (1 : ℂ) ⊗ₜ[ℝ] (Real.pi • P.compactDirection)
      by rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one], R.complexExp_one_tmul,
    ← P.corootSign_eq_exp] at hr
  have hc : Commute (J (R.toUnits c)) (R.complexExp Xrot) := by
    rw [rotationGenerator, TensorProduct.smul_tmul']
    exact commute_complexExp_tmul P.adjoint_corootSign_sum _
  apply mul_left_cancel (a := R.complexExp Xrot)
  rw [← hc.eq, hr, mul_assoc _ _ (R.complexExp Xrot), inv_mul_cancel, mul_one]

theorem commute_corootSign_of_adjoint {g : G} (hg : R.adjoint g H = H) : Commute g c := by
  have hc := commute_complexExp_tmul hg ((Real.pi : ℂ) * Complex.I)
  rw [← P.corootSign_eq_complexExp] at hc
  apply R.toUnits_injective
  rw [map_mul, map_mul]
  apply Units.ext
  apply includeRight_injective
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
  exact congrArg Units.val hc.eq

/-- Complex conjugation sends the split expression for the sign to its inverse. -/
theorem corootSign_inv : c⁻¹ = c := by
  have he := R.complexExp_conj_tmul ((Real.pi : ℂ) * Complex.I) H
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, TensorProduct.neg_tmul,
    R.complexExp_neg, ← P.corootSign_eq_complexExp] at he
  apply R.toUnits_injective
  apply Units.ext
  apply includeRight_injective
  rw [map_inv]
  have hc := congrArg Units.val he.symm
  change (1 : ℂ) ⊗ₜ[ℝ] ((R.toUnits c)⁻¹ : Aˣ).val =
    Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)
      ((1 : ℂ) ⊗ₜ[ℝ] (R.toUnits c : A)) at hc
  rw [Algebra.TensorProduct.map_tmul, map_one] at hc
  exact hc

theorem corootSign_sq : c ^ 2 = 1 := by rw [sq, ← inv_eq_iff_mul_eq_one, P.corootSign_inv]

variable (hh : R.IsThetaStableCartan h) (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include ht hQ in
theorem corootSign_mem_zeroLeviSubgroup : c ∈ Q.zeroLeviSubgroup := by
  apply Q.mem_zeroLeviSubgroup_of_mem_inducing
    (R.maximalCompact.pow_mem P.reflectionRepresentative_mem_maximalCompact 2)
  exact Q.leviSubgroup_le_inducingSubgroup
    ((P.mem_levi_iff_adjoint_coroot hh ht Q hQ c).mpr P.adjoint_corootSign_coroot)

/-- The compact coroot half-period as a point of the norm-one Levi. -/
def wallLeviSign : Q.zeroLeviSubgroup :=
  ⟨c, P.corootSign_mem_zeroLeviSubgroup hh ht Q hQ⟩

@[simp] theorem coe_wallLeviSign : (P.wallLeviSign hh ht Q hQ : G) = c := rfl

theorem wallLeviSign_mem_center : P.wallLeviSign hh ht Q hQ ∈ Subgroup.center Q.zeroLeviSubgroup := by
  apply Subgroup.mem_center_iff.mpr
  intro m
  exact Subtype.ext (P.commute_corootSign_of_adjoint
    ((P.mem_levi_iff_adjoint_coroot hh ht Q hQ m).mp (Q.zeroLeviSubgroup_le_leviSubgroup m.property))).eq

theorem wallLeviSign_sq : P.wallLeviSign hh ht Q hQ ^ 2 = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, P.coe_wallLeviSign, P.corootSign_sq, Subgroup.coe_one]

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
