import Langlands.Representation.RealReductive.DualTorusLattice
import Langlands.Representation.RealReductive.LeviConnectedRealPoints
import Langlands.Representation.RealReductive.NoncompactCartanCorootCocharacter
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # The lattice obstruction for a noncompact imaginary reflection -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix TensorProduct
open Langlands.LinearLieGroup

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "σ" =>
  Units.map (RingHom.toMonoidHom
    (AlgHom.toRingHom (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A))))

namespace RealReductiveGroup

variable (R) {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  {T : h} {U V : R.lieAlgebra}

/-- In the ambient complexification, the half-turn acts on the Cartan as the
root reflection of the noncompact imaginary root. -/
theorem normalizedNoncompactCartanRootPlane_halfTurn_reflection
    (hUV : R.IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) (Z : h) :
    (R.noncompactRootRotation U Real.pi : B) * j ((Z : R.lieAlgebra) : A) *
        (↑(R.noncompactRootRotation U Real.pi)⁻¹ : B) =
      j ((R.rootReflection h α Z : R.lieAlgebra) : A) := by
  let C := R.corootVector h α
  let a := (α C).im
  let s := R.lieAlgebraTraceForm U U
  have hTC : T = s • C :=
    Subtype.ext (hBracket.symm.trans hUV.2.2.2.2)
  have hs : s * a = 1 := by
    rw [hTC, map_smul, Complex.real_smul, Complex.mul_im] at hT
    simpa [a] using hT
  have hs' : s = a⁻¹ := eq_inv_of_mul_eq_one_left hs
  have href : R.rootReflection h α Z = Z - (2 * (α Z).im) • T := by
    rw [R.rootReflection_apply, hTC, smul_smul, hs']
    congr 2
    change 2 / a * (α Z).im = (2 * (α Z).im) * a⁻¹
    ring
  let X : R.complexLieAlgebra := (Real.pi : ℂ) • (Complex.I ⊗ₜ[ℝ] U)
  let Y : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
  have hX : R.complexExp X = R.noncompactRootRotation U Real.pi := by
    simp only [X, noncompactRootRotation, TensorProduct.smul_tmul', smul_eq_mul]
  have hY : R.complexLieToAmbient Y = j ((Z : R.lieAlgebra) : A) := by
    simp only [Y, R.complexLieToAmbient_tmul, Algebra.TensorProduct.includeRight_apply]
  rw [← hX, ← hY, ← R.complexLieToAmbient_expAd]
  have hrot := R.normalizedNoncompactCartanRootPlane_expAd hUV hT hBracket
    (Real.pi : ℂ) Z
  simp only [Complex.cos_pi, Complex.sin_pi, zero_smul, add_zero, neg_one_smul, smul_neg] at hrot
  rw [← sub_eq_add_neg, sub_sub, ← add_smul, ← two_mul] at hrot
  have he : expAd R.complexLieAlgebra X Y =
      (1 : ℂ) ⊗ₜ[ℝ] (R.rootReflection h α Z : R.lieAlgebra) := by
    rw [show expAd R.complexLieAlgebra X Y = _ from hrot, href]
    change _ = (1 : ℂ) ⊗ₜ[ℝ] ((Z : R.lieAlgebra) - (2 * (α Z).im) • (T : R.lieAlgebra))
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      ← IsScalarTower.algebraMap_smul ℂ (2 * (α Z).im)]
    change _ = _ - ((↑(2 * (α Z).im) : ℂ)) • _
    push_cast
    rfl
  rw [he, R.complexLieToAmbient_tmul, Algebra.TensorProduct.includeRight_apply]

end RealReductiveGroup

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent

/-- The complex rotation from the zero Levi, viewed in the complex hull of
the full Levi. -/
def noncompactRootRotationInComplexLeviHull (U : (M₀).lieAlgebra) (t : ℂ) :
    P.complexLeviHull := ⟨(M₀).noncompactRootRotation U t, by
  have hU : (U : A) ∈ P.zeroLevi.lieAlgebra := P.zeroLevi.identityComponent_lieAlgebra ▸ U.property
  obtain ⟨hR, hz⟩ := P.mem_zeroLevi_lieAlgebra.mp hU
  let UL : P.leviGroup.lieAlgebra :=
    ⟨U, P.mem_leviGroup_lieAlgebra.mpr (P.mem_leviLie.mpr
      ⟨hR, fun H hH => ((P.mem_zeroLeviLieAlgebra _).mp hz H hH).1⟩)⟩
  have he : (M₀).noncompactRootRotation U t = P.leviGroup.noncompactRootRotation UL t := by
    simp only [RealReductiveGroup.noncompactRootRotation, RealReductiveGroup.complexExp,
      RealReductiveGroup.complexLieToAmbient_tmul]
    rfl
  rw [he]
  exact P.leviGroup.noncompactRootRotation_mem_complexHull UL t⟩

/-- Coroot coordinates in a Cartan torus of the full Levi, together with a
fixed dual point detecting the coroot, give the lattice obstruction in the
full zero Levi. -/
theorem hasReflectionLatticeObstruction_of_corootCoordinates
    {r : ℕ} {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hh : (M₀).IsCartanSubalgebra h)
    (hUV : (M₀).IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : (M₀).lieAlgebra))
    (C : (Fin r → ℂˣ) →* Bˣ) (hC : Function.Injective C)
    (hcentralizer : ∀ t : Bˣ, t ∈ C.range ↔ t ∈ P.complexLeviHull ∧ ∀ X : h,
      (t : B) * j ((X : (M₀).lieAlgebra) : A) = j ((X : (M₀).lieAlgebra) : A) * (t : B))
    (S : Matrix (Fin r) (Fin r) ℤ) (hS : S * S = 1)
    (hconj : ∀ t : Fin r → ℂˣ, σ (C t) =
      C (fun i => ∏ k, (Units.map Complex.conjAe.toAlgHom.toMonoidHom (t k)) ^ S i k))
    (a : Fin r → ℤ)
    (hcoroot : ∀ x : ℂˣ, (M₀).noncompactCorootCocharacter hh hUV hT hBracket x =
      C (fun i => x ^ a i))
    (d : Fin r → ℂˣ) (hd : ∀ k, (∏ i, d i ^ S i k) = d k)
    (hsign : dualTorusEvaluation d (Multiplicative.ofAdd a) ≠ 1) :
    (M₀).HasReflectionLatticeObstruction P.zeroLevi h α := by
  let x : ℂˣ := Units.mk0 2 (by norm_num)
  have hx : Units.map Complex.conjAe.toAlgHom.toMonoidHom x = x := by
    apply Units.ext
    change starRingEnd ℂ 2 = 2
    exact map_ofNat _ _
  have he := (M₀).noncompactCorootCocharacter_conj hh hUV hT hBracket x
  rw [hx, hcoroot x, hconj, ← map_inv C] at he
  have hi (i : Fin r) :
      (∏ k, (Units.map Complex.conjAe.toAlgHom.toMonoidHom (x ^ a k)) ^ S i k) =
        (x ^ a i)⁻¹ :=
    congrFun (hC he) i
  have ha : S *ᵥ a = -a := by
    funext i
    have hp := hi i
    simp only [map_zpow, hx, ← zpow_mul, mul_comm (a _) (S _ _), ← zpow_neg] at hp
    change (∏ k, zpowersHom ℂˣ x (Multiplicative.ofAdd (S i k * a k))) =
      zpowersHom ℂˣ x (Multiplicative.ofAdd (-a i)) at hp
    rw [← map_prod, ← ofAdd_sum] at hp
    change (S *ᵥ a) i = -a i
    rw [Matrix.mulVec_apply_eq_sum]
    have hg := congrArg (fun y : ℂˣ => ‖(y : ℂ)‖) hp
    change ‖((x ^ (∑ k, S i k * a k) : ℂˣ) : ℂ)‖ =
      ‖((x ^ (-a i) : ℂˣ) : ℂ)‖ at hg
    simp only [Units.val_zpow_eq_zpow_val, Complex.norm_zpow] at hg
    have hxnorm : 1 < ‖(x : ℂ)‖ := by
      change 1 < ‖(2 : ℂ)‖
      norm_num
    exact (zpow_right_strictMono₀ hxnorm).injective hg
  apply (M₀).hasReflectionLatticeObstruction_of_torusCoordinates P.zeroLevi h α
    P.complexLeviHull ((M₀).noncompactRootRotation U Real.pi)
    (P.noncompactRootRotationInComplexLeviHull U Real.pi).property
    (P.zeroLevi_toUnits_mem_complexLeviHull hR)
    ((M₀).normalizedNoncompactCartanRootPlane_halfTurn_reflection hUV hT hBracket)
    C hC hcentralizer S hS hconj a ha (not_eq_sub_mulVec_of_fixed_dual_point S d hd a hsign)
  exact ((M₀).normalizedNoncompactCartanRootPlane_cocycle_eq_coroot_neg_one hh hUV hT hBracket).trans
    (hcoroot (-1))

end ParabolicPair

end Langlands.RealReductive
