import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHeight
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # The positive half-modulus in smooth induction -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.LinearLieGroup GroupScheme
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w b
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The positive square root of the modulus of Levi conjugation on the nilradical. -/
def halfModulus (z : P.leviSubgroup) : ℝ := Real.sqrt (P.nilradicalModulus z)

theorem modulus_eq_abs_det (z : P.leviSubgroup) : P.nilradicalModulus z =
    |P.nilradicalDet ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩| := by
  have key : ∀ (V : Submodule ℝ 𝔸), V = P.nilradical → ∀ T : Module.End ℝ V,
      (∀ Y : V, (T Y : 𝔸) = ((R.toUnits z : 𝔸ˣ) : 𝔸) * Y * (((R.toUnits z)⁻¹ : 𝔸ˣ) : 𝔸)) →
      |LinearMap.det T| = |P.nilradicalDet ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩| := by
    intro V hv T ht
    subst hv
    have he : T = P.nilradicalAd ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩ := by
      apply LinearMap.ext
      intro Y
      apply Subtype.ext
      rw [ht, ParabolicPair.coe_nilradicalAd_apply, R.ad_apply]
    rw [he, P.nilradicalDet_apply]
  exact key _ P.lieSubmodule_contractUnits _ fun Y => rfl

theorem abs_nilradicalDet (s : P.inducingSubgroup) :
    |P.nilradicalDet s| = Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s))) := by
  rw [← Real.sqrt_sq_eq_abs, P.nilradicalDet_sq, show (4 : ℝ) = 2 * 2 from by norm_num,
    mul_assoc, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

theorem modulus_splitCoord (z : P.leviSubgroup) :
    P.nilradicalModulus z = Real.exp (2 * P.rho (P.splitCoord z)) := by
  let s : P.inducingSubgroup := ⟨z, P.leviSubgroup_le_inducingSubgroup z.2⟩
  have he : P.inducingLevi s = z :=
    Subtype.ext (P.inducingLevi_eq z.2 P.nilradicalSubgroup.one_mem (mul_one _))
  rw [modulus_eq_abs_det, abs_nilradicalDet, he]

theorem halfModulus_eq (z : P.leviSubgroup) :
    halfModulus P z = Real.exp (P.rho (P.splitCoord z)) := by
  rw [halfModulus, modulus_splitCoord, two_mul, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le]

theorem halfModulus_mul (z y : P.leviSubgroup) :
    halfModulus P (z * y) = halfModulus P z * halfModulus P y := by
  simp only [halfModulus_eq, P.splitCoord_mul, map_add, Real.exp_add]

variable {P} {Q : ParabolicPair R}

theorem WeylLift.halfModulus_pull (g : G) (h : P.splitPart.map (R.ad g) = Q.splitPart)
    (hc : (WeylLift.ofSplit g h).Carries) (z : Q.leviSubgroup) :
    halfModulus P (WeylLift.fullLevi g h z) = halfModulus Q z := by
  rw [halfModulus_eq, halfModulus_eq, WeylLift.splitCoord_fullLevi, hc.rho]

variable (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

theorem smooth_covariance (F : P.normalizedInductionSmooth σ ν) (g : G)
    (z : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    F.val (g * z * n) = ((halfModulus P z : ℂ) * Complex.exp (ν (P.splitCoord z)))⁻¹ •
      σ.action (P.zeroLeviPart z)⁻¹ (F.val g) := by
  let s : P.inducingSubgroup := ⟨(z : G) * n, P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup z.2) (P.nilradicalSubgroup_le_inducingSubgroup n.2)⟩
  have he : P.inducingLevi s = z := Subtype.ext (P.inducingLevi_eq z.2 n.2 rfl)
  rw [mul_assoc]
  change F.val (g * (s : G)) = _
  rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property,
    P.inducingRep_apply, _root_.smul_apply, map_inv, he, map_inv, P.splitCoord_inv,
    map_neg, map_neg, Complex.ofReal_neg, ← neg_add, Complex.exp_neg, Complex.exp_add,
    halfModulus_eq, Complex.ofReal_exp, mul_comm]

variable {K : Type w} [RCLike K] (M : GroupScheme (Spec (CommRingCat.of K))) [IsAffine M.X.left]
attribute [local instance] archPointTopology

theorem smooth_covariance_height (f : P.leviSubgroup →ₜ* rationalPoints M)
    (lam : ℂ ⊗[ℤ] rationalCharacters M) (F : P.normalizedInductionSmooth σ (archParameter M f lam))
    (g : G) (z : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    F.val (g * z * n) = ((halfModulus P z : ℂ) * Complex.exp (archPairing M (f z) lam))⁻¹ •
      σ.action (P.zeroLeviPart z)⁻¹ (F.val g) := by
  rw [smooth_covariance, archParameter_splitCoord]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
