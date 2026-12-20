import Langlands.Representation.RealReductive.VoganBottomCartan
import Langlands.Representation.RealReductive.AdjointSpinRhoProof

/-! # The determinant twist and periods on the compact Cartan -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup
open scoped TensorProduct
open private isAnalyticallyIntegral_of_periods from
  Langlands.Representation.RealReductive.AdjointSpinRhoProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R) (μ : VoganCompactType.{u,v,w} Q.levi.group)
local notation "L" => Q.levi.group
local notation "V" => Q.noncompactNilradical

private def transferAd (X : (L).kAlgebra) : Module.End ℂ (V) :=
  (LieAlgebra.ad ℂ R.complexLieAlgebra (Q.levi.complexInclusion X)).restrict
    (Q.lie_mem_noncompactNilradical X)

theorem transferTrace_lie (X Y : (L).kAlgebra) : Q.transferTrace ⁅X,Y⁆ = 0 := by
  have h : Q.transferAd ⁅X,Y⁆ = ⁅Q.transferAd X,Q.transferAd Y⁆ := by
    ext1 Z
    apply Subtype.ext
    change ⁅Q.levi.complexInclusion ⁅X.val,Y.val⁆,Z.val⁆ =
      ⁅Q.levi.complexInclusion X.val,⁅Q.levi.complexInclusion Y.val,Z.val⁆⁆ -
      ⁅Q.levi.complexInclusion Y.val,⁅Q.levi.complexInclusion X.val,Z.val⁆⁆
    rw [LieHom.map_lie,leibniz_lie,add_sub_cancel_right]
  change LinearMap.trace ℂ (V) (Q.transferAd ⁅X,Y⁆) = 0
  rw [h,LinearMap.trace_lie]

set_option maxHeartbeats 1000000 in
/-- Lie action on the compact type twisted by the transfer determinant. -/
def transferLie : (L).kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ μ.module.Space where
  toFun X := μ.module.lieAction X + Q.transferTrace X • (1 : Module.End ℂ μ.module.Space)
  map_add' X Y := by rw [map_add,map_add,add_smul]; abel
  map_smul' c X := by rw [map_smul,map_smul,RingHom.id_apply,smul_add,smul_smul,smul_eq_mul]
  map_lie' {X Y} := by
    rw [LieHom.map_lie,Q.transferTrace_lie,zero_smul,add_zero]
    simp only [LieRing.of_associative_ring_bracket,mul_add,add_mul,smul_mul_assoc,
      mul_smul_comm,mul_one,one_mul,smul_add,smul_smul]
    rw [mul_comm (Q.transferTrace Y) (Q.transferTrace X)]
    abel

theorem transferLie_apply (X : (L).kAlgebra) (x : μ.module.Space) :
    Q.transferLie μ X x = μ.module.lieAction X x + Q.transferTrace X • x := rfl

theorem transferLie_eigen (X : (L).kAlgebra) (x : μ.module.Space) (a : ℂ) :
    Q.transferLie μ X x = a • x ↔ μ.module.lieAction X x = (a - Q.transferTrace X) • x := by
  rw [Q.transferLie_apply,sub_smul,eq_sub_iff_add_eq]

variable (X : Q.levi.group.realKAlgebra)
local notation "g" => Q.levi.group.maximalCompactOneParameter X.property
local notation "a" => Q.transferTrace (Q.levi.group.compactTmul 1 X)

theorem transferDeterminant_exp : Q.transferDeterminant (g 1) = Complex.exp (a) := by
  let f := fun t => Q.transferDeterminant (g t)
  have hd (t : ℝ) : HasDerivAt f (f t * (a)) t := by
    have h := (Q.hasDerivAt_transferDeterminant X).const_mul (f t)
    rw [← sub_self t] at h
    refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have he (r s : ℝ) : g (r+s) = g r * g s := Subtype.ext ((L).exp_add_smul X r s)
    simp only [f,← map_mul,← he,add_sub_cancel]
  have hz (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -(a)) * f s) 0 t := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -(a)))
        (Complex.exp ((t : ℂ) * -(a)) * (1 * -(a))) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const (-(a))).cexp
    convert he.mul (hd t) using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) 1 0
  have h0 : g 0 = 1 := ((L).isPairTangent_maximalCompactOneParameter X.property).1
  simp only [f,h0,map_one,Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_mul,
    Complex.exp_zero,Complex.exp_neg] at he
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).mp he |>.symm

theorem transferLie_period (hg : g 1 = 1) (x : μ.module.Space) (hx : x ≠ 0) (c : ℂ)
    (he : Q.transferLie μ ((L).compactTmul 1 X) x = c • x) : Complex.exp c = 1 := by
  have hd := Q.transferDeterminant_exp X
  rw [hg,map_one] at hd
  have he' := μ.action_of_eigen X x (c - (a)) (by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]
    exact (Q.transferLie_eigen μ _ _ _).mp he) 1
  rw [hg,map_one,Module.End.one_apply,Complex.ofReal_one,one_mul,Complex.exp_sub,← hd,div_one] at he'
  exact smul_left_injective ℂ hx (he'.symm.trans (one_smul _ _).symm)

end VoganThetaParabolic

namespace VoganCharacterData.BottomCartan
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} (B : γ.BottomCartan)
  (h : Q.HasRootGeometry γ.cartan γ.weight) {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "C" => R.compactModel
local notation "L" => Q.levi.group

theorem lift_period (Y : B.T) (hy : (C).exp Y = 1) :
    (L).maximalCompactOneParameter (B.lift h Y).property 1 = 1 := by
  apply Subtype.ext
  change (L).exp ((1 : ℝ) • (B.lift h Y).val) = 1
  rw [one_smul]
  apply (L).toUnits_injective
  rw [map_one]
  apply Units.ext
  rw [coe_toUnits_exp]
  have he := congrArg (fun k => ((C).toUnits k : A)) hy
  rw [coe_toUnits_exp,map_one] at he
  have hv : ((B.lift h Y).val : A) = (Y.val : A) :=
    (congrArg (fun X : R.realKAlgebra => (X.val : A)) (B.lift_eq h Y)).trans (R.compactModelReal_val _)
  rw [hv]; exact he

theorem integral_of_eigen (lam : B.T →ₗ[ℝ] ℂ) (x : μ.module.Space) (hx : x ≠ 0)
    (he : ∀ Y : B.T, Q.transferLie μ ((L).compactTmul 1 (B.lift h Y)) x = lam Y • x) :
    (C).IsAnalyticallyIntegral B.T lam := by
  apply isAnalyticallyIntegral_of_periods (C) B.ht lam
  intro Y hy
  exact Q.transferLie_period μ _ (B.lift_period h Y hy) x hx _ (he Y)

theorem transfer_of_eigen (lam : B.T →ₗ[ℝ] ℂ) (x : μ.module.Space) (hx : x ≠ 0)
    (he : ∀ Y : B.T, Q.transferLie μ ((L).compactTmul 1 (B.lift h Y)) x = lam Y • x) :
    Q.IsTransferWeight μ lam := by
  refine ⟨x,hx,fun Y => ⟨_,B.lift_tmul h (-Complex.I) Y, (Q.transferLie_eigen μ _ _ _).mp ?_⟩⟩
  have hl : (L).compactTmul (-Complex.I) (B.lift h Y) =
      (-Complex.I) • (L).compactTmul 1 (B.lift h Y) := by
    apply Subtype.ext
    change _ = (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] (B.lift h Y).val)
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]; rfl
  rw [hl,map_smul,LinearMap.smul_apply,he,smul_smul]

end VoganCharacterData.BottomCartan
end Langlands.RealReductive
