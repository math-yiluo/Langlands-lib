import Langlands.Representation.RealReductive.VoganSplitNormalizer
import Langlands.Representation.RealReductive.CayleyLeviCenter

/-! # The sign attached to a restricted coroot -/

noncomputable section
open scoped TensorProduct Real
open private includeRight_injective from Langlands.Representation.RealReductive.InnerTypeConnectedProof
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "J" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (j : A →ₐ[ℝ] B)))

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- Exponentiate the split algebra at the imaginary half-period. -/
def splitPhase : Multiplicative P.splitPart →* (B)ˣ :=
  MonoidHom.mk' (fun X => R.complexExp (((π : ℂ) * Complex.I) ⊗ₜ[ℝ]
    P.splitLieInclusion (Multiplicative.toAdd X))) fun X Y => by
      rw [toAdd_mul,map_add,TensorProduct.tmul_add]
      apply R.complexExp_add_of_lie_eq_zero
      have he : ⁅P.splitLieInclusion X.toAdd,P.splitLieInclusion Y.toAdd⁆ = 0 :=
        Subtype.ext (sub_eq_zero.mpr (P.commute _ X.toAdd.property _ Y.toAdd.property))
      rw [LieAlgebra.ExtendScalars.bracket_tmul,he,TensorProduct.tmul_zero]

end ParabolicPair

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α β γ : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)

/-- A lift of the reflection in the compact Weyl normalizer. -/
def reflection : P.compactWeylNormalizer :=
  ⟨R.maximalCompactOneParameter D.compactGenerator.property (π / 2),D.quarter_mem⟩

theorem reflection_val : (D.reflection.val : G) = D.splitTriple.reflectionRepresentative := by
  have he : (D.compactGenerator : R.lieAlgebra) = D.splitTriple.compactDirection :=
    (sub_eq_add_neg _ _).symm
  change R.exp ((π / 2) • (D.compactGenerator : R.lieAlgebra)) = _
  rw [he]; rfl

theorem ad_reflection (X : P.splitPart) :
    R.ad (D.reflection.val : G) X = ((X - α X • D.coroot : P.splitPart) : A) := by
  let Y : P.splitLiePart := ⟨P.splitLieInclusion X,X.property⟩
  have he := congrArg (fun Z : R.lieAlgebra => (Z : A)) (D.splitTriple.adjoint_reflectionRepresentative Y)
  rw [D.reflection_val,R.ad_apply]
  simp only [R.coe_adjoint_apply] at he
  exact he

theorem corootSign_mem : D.splitTriple.corootSign ∈ P.zeroLeviSubgroup := by
  apply P.mem_zeroLeviSubgroup_of_mem_inducing
    (R.maximalCompact.pow_mem D.splitTriple.reflectionRepresentative_mem_maximalCompact 2)
  apply P.leviSubgroup_le_inducingSubgroup
  rw [P.mem_leviSubgroup]
  intro X hX
  let H : P.splitPart := ⟨X,hX⟩
  change R.ad (D.splitTriple.reflectionRepresentative ^ 2) H = (H : A)
  rw [← D.reflection_val,sq,R.ad_mul,D.ad_reflection,D.ad_reflection]
  congr 1
  rw [map_sub,map_smul,smul_eq_mul,D.coroot_value]
  module

/-- The square of the compact reflection lift as an element of the zero Levi. -/
def sign : P.zeroLeviSubgroup := ⟨D.splitTriple.corootSign,D.corootSign_mem⟩

theorem reflection_sq : (D.reflection.val : G) ^ 2 = D.sign := by
  rw [D.reflection_val]; rfl

theorem sign_sq : D.sign ^ 2 = 1 := Subtype.ext D.splitTriple.corootSign_sq

theorem sign_phase : J (R.toUnits (D.sign : G)) =
    P.splitPhase (Multiplicative.ofAdd D.coroot) := D.splitTriple.corootSign_eq_complexExp

private theorem ext_zeroLevi {x y : P.zeroLeviSubgroup}
    (h : J (R.toUnits (x : G)) = J (R.toUnits (y : G))) : x = y := by
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  apply includeRight_injective
  exact congrArg Units.val h

theorem sign_eq (E : VoganRealRootTriple P β) (h : D.coroot = E.coroot) : D.sign = E.sign := by
  apply ext_zeroLevi
  rw [D.sign_phase,E.sign_phase,h]

theorem sign_zsmul (E : VoganRealRootTriple P β) (n : ℤ) (h : D.coroot = n • E.coroot) :
    D.sign = E.sign ^ n := by
  apply ext_zeroLevi
  rw [Subgroup.coe_zpow,map_zpow,map_zpow,D.sign_phase,E.sign_phase,h,
    ofAdd_zsmul,map_zpow]

theorem sign_add_zsmul (E : VoganRealRootTriple P β) (F : VoganRealRootTriple P γ) (n : ℤ)
    (h : D.coroot = E.coroot + n • F.coroot) : D.sign = E.sign * F.sign ^ n := by
  apply ext_zeroLevi
  rw [Subgroup.coe_mul,Subgroup.coe_zpow,map_mul,map_zpow,map_mul,map_zpow,D.sign_phase,
    E.sign_phase,F.sign_phase,h,ofAdd_add,ofAdd_zsmul,map_mul,map_zpow]

end VoganRealRootTriple
end Langlands.RealReductive
