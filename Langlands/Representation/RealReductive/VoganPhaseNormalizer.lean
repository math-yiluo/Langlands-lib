import Langlands.Representation.RealReductive.VoganSingularCoordinates
import Langlands.Representation.RealReductive.VoganReflectionGeneration

/-! # Split phases acting on the compact normalizer -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct Real
open Langlands.LinearLieGroup
open private includeRight_injective instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)
local notation "B" => ℂ ⊗[ℝ] A
local notation "J" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom
  (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)))
local notation "N" => P.compactWeylNormalizer
private local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B

/-- Realize the compact Weyl normalizer in the complexified ambient algebra. -/
def normalizerUnit : N →* (B)ˣ :=
  (J).comp (R.toUnits.comp (R.maximalCompact.subtype.comp (N).subtype))

theorem normalizerUnit_injective : Function.Injective P.normalizerUnit := by
  intro k l he
  apply Subtype.ext
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  apply includeRight_injective
  exact congrArg Units.val he

theorem normalizerUnit_splitPhase (k : N) (X : P.splitPart) :
    P.normalizerUnit k * P.splitPhase (Multiplicative.ofAdd X) = P.splitPhase (Multiplicative.ofAdd (P.compactSplitAction k X)) * P.normalizerUnit k := by
  let g := R.toUnits (k.val : G)
  let z := (π : ℂ) * Complex.I
  have he : (g : A) * (X : A) = (P.compactSplitAction k X : A) * (g : A) := by
    change _ = R.ad (k.val : G) X * (g : A)
    rw [R.ad_apply,mul_assoc _ _ (g : A)]
    simp [g]
  apply Units.ext
  change ((1 : ℂ) ⊗ₜ[ℝ] (g : A)) * (R.complexExp (z ⊗ₜ[ℝ] P.splitLieInclusion X) : B) =
    (R.complexExp (z ⊗ₜ[ℝ] P.splitLieInclusion (P.compactSplitAction k X)) : B) * ((1 : ℂ) ⊗ₜ[ℝ] (g : A))
  simp only [RealReductiveGroup.complexExp,coe_expUnit,R.complexLieToAmbient_tmul]
  change SemiconjBy ((1 : ℂ) ⊗ₜ[ℝ] (g : A)) (NormedSpace.exp (z ⊗ₜ[ℝ] (X : A)))
    (NormedSpace.exp (z ⊗ₜ[ℝ] (P.compactSplitAction k X : A)))
  apply SemiconjBy.exp_right
  rw [SemiconjBy,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    he,one_mul,mul_one]

variable {P}
namespace IntegralDirection
variable (H : P.IntegralDirection) {α : Module.Dual ℝ P.splitPart}
local notation "F" => P.normalizerUnit
local notation "uH" => P.splitPhase (Multiplicative.ofAdd H.point)

theorem phase_fixed {k : N} (hk : (k.val : G) ∈ P.zeroLeviSubgroup) :
    SemiconjBy uH (F k) (F k) := by
  have he := P.normalizerUnit_splitPhase k H.point
  rw [P.compactSplitAction_eq_of_mem_zeroLevi hk] at he
  exact he.symm

theorem phase_reflection (D : VoganRealRootTriple P α) (n : ℤ) (he : α H.point = (n : ℝ)) :
    SemiconjBy uH (F D.reflection) (((F D.reflection)^2)^n * F D.reflection) := by
  have hs : (F D.reflection)^2 = P.splitPhase (Multiplicative.ofAdd D.coroot) := by
    change (J (R.toUnits (D.reflection.val : G)))^2 = _
    rw [← map_pow,← map_pow,D.reflection_sq,D.sign_phase]
  have hu : P.splitPhase (Multiplicative.ofAdd (P.compactSplitAction D.reflection H.point)) = uH * (((F D.reflection)^2) ^ n)⁻¹ := by
    rw [D.compactSplitAction_reflection,he,Int.cast_smul_eq_zsmul,hs,sub_eq_add_neg,
      ofAdd_add,ofAdd_neg,ofAdd_zsmul,map_mul,map_inv,map_zpow]
  have hc := P.normalizerUnit_splitPhase D.reflection H.point
  rw [hu] at hc
  rw [SemiconjBy,mul_assoc,hc]
  have hcomm : Commute uH (((F D.reflection)^2) ^ n) := by
    rw [hs,← map_zpow]
    exact (Commute.all _ _).map _
  rw [← mul_assoc,← mul_assoc,← hcomm.eq,mul_assoc uH _ (_⁻¹),mul_inv_cancel,mul_one]

theorem phase_reflection_parity (D : VoganRealRootTriple P α) (ha : P.IsRoot α) :
    SemiconjBy uH (F D.reflection) (F D.reflection) ∨
      SemiconjBy uH (F D.reflection) (F D.reflection)⁻¹ := by
  obtain ⟨n,he⟩ := H.integral ha
  have hs := H.phase_reflection D n he
  have hsq : ((F D.reflection)^2)^2 = 1 := by
    change ((J (R.toUnits (D.reflection.val : G)))^2)^2 = 1
    rw [← map_pow,← map_pow,← map_pow,← map_pow,D.reflection_sq,← Subgroup.coe_pow,D.sign_sq,
      Subgroup.coe_one,map_one,map_one]
  have hz : ∀ m : ℤ, ((F D.reflection)^2)^(2*m : ℤ) = 1 := by
    intro m
    rw [zpow_mul,show ((F D.reflection)^2)^(2 : ℤ) = 1 by norm_cast,one_zpow]
  rcases Int.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [← two_mul,hz,one_mul] at hs
    exact .inl hs
  · rw [zpow_add,hz,one_mul,zpow_one] at hs
    right
    have he' : (F D.reflection)^2 * F D.reflection = (F D.reflection)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [mul_assoc,← sq,← sq,hsq]
    rwa [he'] at hs

private def phaseDomain : Subgroup N where
  carrier := {k | ∃ j : N, SemiconjBy uH (F k) (F j) ∧ SemiconjBy uH (F j) (F k)}
  one_mem' := ⟨1,by rw [map_one]; exact SemiconjBy.one_right _,
    by rw [map_one]; exact SemiconjBy.one_right _⟩
  mul_mem' := by
    rintro k l ⟨j,hj,hj'⟩ ⟨i,hi,hi'⟩
    exact ⟨j*i,by rw [map_mul,map_mul]; exact hj.mul_right hi,
      by rw [map_mul,map_mul]; exact hj'.mul_right hi'⟩
  inv_mem' := by
    rintro k ⟨j,hj,hj'⟩
    exact ⟨j⁻¹,by rw [map_inv,map_inv]; exact hj.inv_right,
      by rw [map_inv,map_inv]; exact hj'.inv_right⟩

variable (hR : R.IsInnerType) (hp : P.IsMinimal)
include hR hp in
private theorem exists_partner (k : N) :
    ∃ j : N, SemiconjBy uH (F k) (F j) ∧ SemiconjBy uH (F j) (F k) := by
  have hr : P.reflectionSubgroup hp ≤ H.phaseDomain := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨a,rfl⟩
    let D := P.rootTriple hp a.property.1
    rcases H.phase_reflection_parity D a.property.1 with he|he
    · exact ⟨D.reflection,he,he⟩
    · exact ⟨D.reflection⁻¹,by rw [map_inv]; exact he,
        by rw [map_inv]; simpa only [inv_inv] using he.inv_right⟩
  obtain ⟨j,hj,hm⟩ := P.exists_reflection_correction hR hp k
  have hmem : j*k ∈ H.phaseDomain := ⟨_,H.phase_fixed hm,H.phase_fixed hm⟩
  exact ((H.phaseDomain).mul_mem_cancel_left (hr hj)).mp hmem

private theorem partner_unique {k i j : N} (hi : SemiconjBy uH (F k) (F i))
    (hj : SemiconjBy uH (F k) (F j)) : i = j :=
  P.normalizerUnit_injective (mul_right_cancel (hi.symm.trans hj))

/-- Conjugation by the split phase, restricted to the real compact normalizer. -/
def normalizerTwist : N ≃* N where
  toFun k := (H.exists_partner hR hp k).choose
  invFun k := (H.exists_partner hR hp k).choose
  left_inv k := H.partner_unique (H.exists_partner hR hp _).choose_spec.1
    (H.exists_partner hR hp k).choose_spec.2
  right_inv k := H.partner_unique (H.exists_partner hR hp _).choose_spec.1
    (H.exists_partner hR hp k).choose_spec.2
  map_mul' k j := H.partner_unique (H.exists_partner hR hp (k*j)).choose_spec.1 (by
    rw [map_mul,map_mul]
    exact (H.exists_partner hR hp k).choose_spec.1.mul_right (H.exists_partner hR hp j).choose_spec.1)

theorem normalizerTwist_spec (k : N) :
    SemiconjBy uH (F k) (F (H.normalizerTwist hR hp k)) :=
  (H.exists_partner hR hp k).choose_spec.1

theorem normalizerTwist_involutive : Function.Involutive (H.normalizerTwist hR hp) :=
  (H.normalizerTwist hR hp).left_inv

theorem normalizerTwist_fixed {k : N} (hk : (k.val : G) ∈ P.zeroLeviSubgroup) :
    H.normalizerTwist hR hp k = k :=
  H.partner_unique (H.normalizerTwist_spec hR hp k) (H.phase_fixed hk)

theorem normalizerTwist_reflection (D : VoganRealRootTriple P α) (n : ℤ)
    (he : α H.point = (n : ℝ)) :
    H.normalizerTwist hR hp D.reflection = (D.reflection^2)^n * D.reflection := by
  apply H.partner_unique (H.normalizerTwist_spec hR hp _)
  rw [map_mul,map_zpow,map_pow]
  exact H.phase_reflection D n he

theorem normalizerTwist_reflection_or_inv (D : VoganRealRootTriple P α) (ha : P.IsRoot α) :
    H.normalizerTwist hR hp D.reflection = D.reflection ∨
      H.normalizerTwist hR hp D.reflection = D.reflection⁻¹ := by
  rcases H.phase_reflection_parity D ha with he|he
  · exact .inl (H.partner_unique (H.normalizerTwist_spec hR hp _) he)
  · exact .inr (H.partner_unique (H.normalizerTwist_spec hR hp _) (by rw [map_inv]; exact he))

end IntegralDirection
end Langlands.RealReductive.ParabolicPair
