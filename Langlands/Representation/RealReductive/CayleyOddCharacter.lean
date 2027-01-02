import Langlands.Representation.RealReductive.CayleyEvenRoots
import Langlands.Representation.RealReductive.CayleyLeviCenter

/-! # Vanishing real roots with a common odd character -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private includeRight_injective from Langlands.Representation.RealReductive.InnerTypeConnectedProof
open private adjoint_daggerLie_of_mem_maximalCompact from
  Langlands.Representation.RealReductive.RealCartanRootReflection
open private isSl2Triple_tmul from Langlands.Representation.RealReductive.CayleyCorootCoverage
open private exists_int_of_lie_eq_smul from Langlands.Representation.RealReductive.CartanRootMultiplicity
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α β γ : h →ₗ[ℝ] ℂ}
set_option maxHeartbeats 2000000

namespace RealCartanRootTriple
variable (C : R.RealCartanRootTriple h α) (D : R.RealCartanRootTriple h β)
local notation "w" => D.reflectionRepresentative

/-- The half-period of the coroot as a point of the compact Cartan part. -/
def cartanCorootSign : R.cartanCompactPart h := by
  have hk := R.maximalCompact.pow_mem C.reflectionRepresentative_mem_maximalCompact 2
  refine ⟨⟨C.corootSign,R.maximalCompact_le_zeroGroup hk⟩,?_,hk⟩
  intro Z hZ
  let Y : h := ⟨Z,hZ⟩
  have he (X : h) : R.adjoint C.reflectionRepresentative (X : R.lieAlgebra) =
      (C.realCartanReflection X : R.lieAlgebra) := C.adjoint_reflectionRepresentative X
  change R.adjoint C.corootSign (Y : R.lieAlgebra) = (Y : R.lieAlgebra)
  rw [corootSign,sq,map_mul,LinearEquiv.mul_apply,he,he,C.realCartanReflection_involutive]

private theorem adjoint_lie_reflection (Y : h) (X : R.lieAlgebra) :
    ⁅(Y : R.lieAlgebra), R.adjoint w X⁆ =
      R.adjoint w ⁅(D.realCartanReflection Y : R.lieAlgebra), X⁆ := by
  have he : R.adjoint w (D.realCartanReflection Y : R.lieAlgebra) = (Y : R.lieAlgebra) :=
    (D.adjoint_reflectionRepresentative (D.realCartanReflection Y)).trans
      (congrArg Subtype.val (D.realCartanReflection_involutive Y))
  rw [R.adjoint_lie,he]

/-- Transport a normalized triple by the reflection of a second triple. -/
def reflectedTriple : R.RealCartanRootTriple h (α.comp D.realCartanReflection) where
  positive := R.adjoint w C.positive
  coroot := D.realCartanReflection C.coroot
  positive_bracket Y := by
    rw [D.adjoint_lie_reflection, C.positive_bracket, map_smul, LinearMap.comp_apply]
  negative_bracket Y := by
    rw [← adjoint_daggerLie_of_mem_maximalCompact D.reflectionRepresentative_mem_maximalCompact,
      D.adjoint_lie_reflection, C.negative_bracket,map_smul, LinearMap.comp_apply]
  coroot_value := by rw [LinearMap.comp_apply,D.realCartanReflection_involutive,C.coroot_value]
  bracket := by
    rw [← adjoint_daggerLie_of_mem_maximalCompact D.reflectionRepresentative_mem_maximalCompact,
      ← R.adjoint_lie,C.bracket]
    exact D.adjoint_reflectionRepresentative _

local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "J" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (j : A →ₐ[ℝ] B)))

/-- Exponentiation at the imaginary half-period is multiplicative on the Cartan. -/
def cartanPhase (hh : R.IsCartanSubalgebra h) : Multiplicative h →* (B)ˣ :=
  MonoidHom.mk' (fun X => R.complexExp (((Real.pi : ℂ) * Complex.I) ⊗ₜ[ℝ]
    (X.toAdd : R.lieAlgebra))) fun X Y => by
      rw [toAdd_mul, show ((X.toAdd + Y.toAdd : h) : R.lieAlgebra) =
        (X.toAdd : R.lieAlgebra) + (Y.toAdd : R.lieAlgebra) from rfl,TensorProduct.tmul_add]
      apply R.complexExp_add_of_lie_eq_zero
      rw [LieAlgebra.ExtendScalars.bracket_tmul,
        lie_eq_zero_of_isCartanSubalgebra hh X.toAdd.property Y.toAdd.property,TensorProduct.tmul_zero]

theorem cartanCorootSign_phase (hh : R.IsCartanSubalgebra h) :
    J (R.toUnits ((C.cartanCorootSign : R.zeroGroup) : G)) =
      cartanPhase hh (Multiplicative.ofAdd C.coroot) := C.corootSign_eq_complexExp

theorem cartanCorootSign_add_zsmul (E : R.RealCartanRootTriple h γ)
    (hh : R.IsCartanSubalgebra h) (n : ℤ) (he : E.coroot = C.coroot + n • D.coroot) :
    E.cartanCorootSign = C.cartanCorootSign * D.cartanCorootSign ^ n := by
  have hi {x y : R.cartanCompactPart h}
      (hx : J (R.toUnits ((x : R.zeroGroup) : G)) = J (R.toUnits ((y : R.zeroGroup) : G))) : x = y := by
    apply Subtype.ext
    apply Subtype.ext
    apply R.toUnits_injective
    apply Units.ext
    apply includeRight_injective
    exact congrArg Units.val hx
  apply hi
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_zpow,Subgroup.coe_zpow,map_mul,map_zpow,
    map_mul,map_zpow,C.cartanCorootSign_phase hh,D.cartanCorootSign_phase hh,
    E.cartanCorootSign_phase hh,he,ofAdd_add,ofAdd_zsmul,map_mul,map_zpow]

theorem exists_odd_of_mem_negativeCorootRoots (hb : β ∈ C.negativeCorootRoots) :
    ∃ k : ℤ, β C.coroot = k ∧ Odd k := by
  obtain ⟨Y,hY,hy⟩ := (R.cartanRootSpace h β).ne_bot_iff.mp hb.1.2
  obtain ⟨k,hk⟩ := exists_int_of_lie_eq_smul R (isSl2Triple_tmul C) hy
    ((R.mem_cartanRootSpace h).mp hY C.coroot)
  refine ⟨k,hk,?_⟩
  rcases Int.even_or_odd k with he|ho
  · have hp := hb.2
    rw [hk,mul_comm,Complex.exp_int_mul,Complex.exp_pi_mul_I,he.neg_one_zpow] at hp
    norm_num at hp
  · exact ho

theorem reflectedTriple_sign (hh : R.IsCartanSubalgebra h) (hb : β ∈ C.negativeCorootRoots) :
    (C.reflectedTriple D).cartanCorootSign = C.cartanCorootSign * D.cartanCorootSign := by
  obtain ⟨k,hk,ho⟩ := C.exists_odd_of_mem_negativeCorootRoots hb
  have he : (C.reflectedTriple D).coroot = C.coroot + (-k) • D.coroot := by
    change C.coroot - (β C.coroot).re • D.coroot = _
    rw [hk,Complex.intCast_re,Int.cast_smul_eq_zsmul,neg_smul,sub_eq_add_neg]
  rw [C.cartanCorootSign_add_zsmul D _ hh _ he]
  have hs : D.cartanCorootSign ^ 2 = 1 := Subtype.ext (Subtype.ext D.corootSign_sq)
  obtain ⟨m,hm⟩ := ho.neg
  rw [hm,zpow_add,zpow_mul,zpow_one, zpow_ofNat,hs,one_zpow,one_mul]

end RealCartanRootTriple

/-- Each vanishing root is real and the same compact Cartan character takes the value
`-1` at all its coroot signs. -/
def IsOddOn (χ : R.cartanCompactPart h →* ℂˣ) (U : Set h) : Prop :=
  ∀ α, R.IsCartanRoot h α → (∀ Z ∈ U, α Z = 0) → R.IsRealCartanRoot h α ∧
    ∀ C : R.RealCartanRootTriple h α, χ C.cartanCorootSign = -1

theorem IsOddOn.even {χ : R.cartanCompactPart h →* ℂˣ} {U : Set h}
    (ho : IsOddOn χ U) (hh : R.IsThetaStableCartan h) : R.HasEvenRealPairingsOn U := by
  intro α ha hz
  refine ⟨(ho α ha hz).1,?_⟩
  intro C β hb hw
  obtain ⟨D⟩ := R.nonempty_realCartanRootTriple hh (ho β hb.1 hw).1
  have he := (ho _ (D.isCartanRoot_realCartanReflection ha)
    (fun Z hZ => by rw [LinearMap.comp_apply,D.realCartanReflection_fixed
      (show (β Z).re = 0 from congrArg Complex.re (hw Z hZ)),hz Z hZ])).2 (C.reflectedTriple D)
  rw [C.reflectedTriple_sign D hh.1 hb,map_mul,(ho α ha hz).2 C,(ho β hb.1 hw).2 D] at he
  have hv := congrArg Units.val he
  norm_num at hv

end Langlands.RealReductive.RealReductiveGroup
