import Langlands.Representation.RealReductive.InductionExtension
import Langlands.Representation.RealReductive.NormalizedInductionCentralCharacterStatement
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-!
# Central character of normalized induction

On the dense smooth vectors, covariance computes the action of a central
element from its zero-Levi component and its split coordinate.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The centre acts by a character on normalized induction when it does so on
the inducing representation. -/
theorem normalizedInductionCentralCharacter :
    NormalizedInductionCentralCharacterStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ ν ωM hωM
  have hlevi : Subgroup.center G ≤ P.leviSubgroup := by
    intro z hz H hH
    rw [R.ad_apply]
    have h := congrArg (fun X : R.lieAlgebra => (X : 𝔸))
      (R.adjoint_eq_self_of_mem_center hz ⟨H, P.splitPart_le hH⟩)
    simpa only [R.coe_adjoint_apply] using h
  let centerLevi : Subgroup.center G →* P.leviSubgroup := Subgroup.inclusion hlevi
  let centerZeroLevi : Subgroup.center G →* Subgroup.center P.zeroLeviSubgroup :=
    (P.zeroLeviPart.comp centerLevi).codRestrict (Subgroup.center P.zeroLeviSubgroup) (by
      intro z
      apply Subgroup.mem_center_iff.mpr
      intro m
      let l : P.leviSubgroup := ⟨m, m.property.1⟩
      have hl : P.zeroLeviPart l = m := by
        apply Subtype.ext
        simpa only [P.splitPartExp_zero, mul_one] using
          P.zeroLeviPart_mul_splitPartExp_of_mem (m := l) m.property 0
      have hzm : l * centerLevi z = centerLevi z * l :=
        Subtype.ext (Subgroup.mem_center_iff.mp z.property m.val)
      change m * P.zeroLeviPart (centerLevi z) = P.zeroLeviPart (centerLevi z) * m
      simpa only [map_mul, hl] using congrArg P.zeroLeviPart hzm)
  let exponential : P.leviSubgroup →* ℂˣ :=
    { toFun := fun l => Units.mk0 (Complex.exp (ν (P.splitCoord l) + P.rho (P.splitCoord l)))
        (Complex.exp_ne_zero _)
      map_one' := Units.ext (by simp [P.splitCoord_one])
      map_mul' := fun a b => Units.ext (by
        simp only [Units.val_mk0, Units.val_mul, P.splitCoord_mul, map_add, Complex.ofReal_add,
          ← Complex.exp_add]
        congr 1
        abel) }
  let ω : Subgroup.center G →* ℂˣ :=
    { toFun := fun z => exponential (centerLevi z) * ωM (centerZeroLevi z)
      map_one' := by simp
      map_mul' := fun z z' => by
        simp only [map_mul]
        ac_rfl }
  let centerInducing : Subgroup.center G →* P.inducingSubgroup :=
    Subgroup.inclusion (hlevi.trans P.leviSubgroup_le_inducingSubgroup)
  have hinducing (z : Subgroup.center G) : P.inducingLevi (centerInducing z) = centerLevi z :=
    Subtype.ext (P.inducingLevi_eq (hlevi z.property) P.nilradicalSubgroup.one_mem (mul_one z.val))
  refine ⟨ω, fun z v => ?_⟩
  have haction : P.normalizedInductionRep σ ν (z : G) =
      (ω z : ℂ) • ContinuousLinearMap.id ℂ (P.normalizedInductionSpace σ ν) := by
    apply P.ext_of_normalizedInductionEmbed σ ν
    intro F
    rw [P.normalizedInductionRep_embed σ ν]
    change P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν z F) =
      (ω z : ℂ) • P.normalizedInductionEmbed σ ν F
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    funext g
    rw [P.normalizedInductionTranslation_apply]
    change F.val (z.val⁻¹ * g) = (ω z : ℂ) • F.val g
    rw [← Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem z.property) g]
    change F.val (g * ((centerInducing z)⁻¹ : P.inducingSubgroup).val) =
      (ω z : ℂ) • F.val g
    rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property g
      (centerInducing z)⁻¹, inv_inv, P.inducingRep_apply, hinducing]
    have hσ := hωM (centerZeroLevi z) (F.val g)
    change σ.action (P.zeroLeviPart (centerLevi z)) (F.val g) =
      (ωM (centerZeroLevi z) : ℂ) • F.val g at hσ
    rw [smul_apply, hσ, smul_smul]
    rfl
  exact congrArg (fun T => T v) haction

end Langlands.RealReductive
