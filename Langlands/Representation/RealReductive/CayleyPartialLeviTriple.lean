import Langlands.Representation.RealReductive.CayleyPartialLeviCartan

/-! # Restriction of real root triples to a connected zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α β : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (Q : ParabolicPair R)
  (hle : Q.splitPart ≤ (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hz : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (α Z).re = 0)
set_option maxHeartbeats 2000000
local notation "M" => Q.zeroLevi.identityComponent
local notation "T" => Q.partialLeviCartan h
local notation "ι" => Q.partialLeviCartanInclusion h

include C in
/-- For the split line of a second triple, the vanishing test follows
from commutation of the compact direction with its positive vector. -/
theorem vanishes_on_corootLine (B : R.RealCartanRootTriple h β)
    (hQ : Q.splitPart = Submodule.span ℝ ({((B.coroot : R.lieAlgebra) : A)} : Set A))
    (hc : ⁅C.compactDirection,B.positive⁆ = 0)
    (Z : h) (hZ : ((Z : R.lieAlgebra) : A) ∈ Q.splitPart) : (α Z).re = 0 := by
  rw [hQ, Submodule.mem_span_singleton] at hZ
  obtain ⟨r,hr⟩ := hZ
  rw [← show r • B.coroot = Z from Subtype.ext (Subtype.ext hr), map_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero C B hc]
  ring

include hle hz in
private theorem vectors_mem_leviLie : (C.positive : A) ∈ Q.leviLie ∧
    (R.daggerLie C.positive : A) ∈ Q.leviLie := by
  refine ⟨⟨C.positive.property, fun X hX => ?_⟩,⟨(R.daggerLie C.positive).property, fun X hX => ?_⟩⟩
  · let Z : h := ⟨⟨X,Q.splitPart_le hX⟩,Q.splitPart_mem_cartan_of_le hle hX⟩
    have he := C.positive_bracket Z
    rw [hz Z hX, zero_smul] at he
    exact (show Commute X (C.positive : A) from sub_eq_zero.mp (congrArg Subtype.val he)).symm
  · let Z : h := ⟨⟨X,Q.splitPart_le hX⟩,Q.splitPart_mem_cartan_of_le hle hX⟩
    have he := C.negative_bracket Z
    rw [hz Z hX, neg_zero, zero_smul] at he
    exact (show Commute X (R.daggerLie C.positive : A) from sub_eq_zero.mp (congrArg Subtype.val he)).symm

include hle hz in
theorem coroot_mem_connectedZeroLevi : ((C.coroot : R.lieAlgebra) : A) ∈ (M).lieAlgebra := by
  obtain ⟨he,hf⟩ := C.vectors_mem_leviLie Q hle hz
  rw [← C.bracket]
  exact Q.bracket_mem_connectedZeroLevi he hf

include hh hle hz in
theorem positive_mem_connectedZeroLevi : (C.positive : A) ∈ (M).lieAlgebra := by
  have hb : (⁅(C.coroot : R.lieAlgebra),C.positive⁆ : R.lieAlgebra).val ∈ (M).lieAlgebra :=
    Q.bracket_mem_connectedZeroLevi (Q.cartan_mem_leviLie hh hle C.coroot.property)
      (C.vectors_mem_leviLie Q hle hz).1
  rw [C.positive_bracket, C.coroot_value, SetLike.val_smul] at hb
  simpa only [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using
    (M).lieAlgebra.smul_mem (2 : ℝ)⁻¹ hb

/-- Restriction of a normalized triple whose root vanishes on the chosen
split part. The positive vector and coroot retain their ambient values. -/
def partialLeviTriple : (M).RealCartanRootTriple T (α.comp ι) where
  positive := ⟨_,C.positive_mem_connectedZeroLevi hh Q hle hz⟩
  coroot := ⟨⟨_,C.coroot_mem_connectedZeroLevi Q hle hz⟩,C.coroot.property⟩
  positive_bracket Z := Subtype.ext (congrArg (fun Y : R.lieAlgebra => (Y : A)) (C.positive_bracket (ι Z)))
  negative_bracket Z := Subtype.ext (congrArg (fun Y : R.lieAlgebra => (Y : A)) (C.negative_bracket (ι Z)))
  coroot_value := C.coroot_value
  bracket := Subtype.ext (congrArg (fun Y : R.lieAlgebra => (Y : A)) C.bracket)

include C hh hle hz in
/-- The restricted real-valued weight is a root. -/
theorem isRealCartanRoot_partialLevi (hr : R.IsRealCartanRoot h α) :
    (M).IsRealCartanRoot T (α.comp ι) :=
  (C.partialLeviTriple hh Q hle hz).isRealCartanRoot_of_im_eq_zero (fun Z => hr.2 (ι Z))

theorem corootSign_partialLeviTriple :
    (((C.partialLeviTriple hh Q hle hz).corootSign : Q.zeroLeviSubgroup) : G) = C.corootSign := by
  rw [corootSign_eq_exp, corootSign_eq_exp, Q.zeroLevi.identityComponent_exp_coe, Q.coe_zeroLevi_exp]
  rfl

/-- The commuting relation needed for inverse Cayley transport is
inherited by the restricted triples. -/
theorem lie_compactDirection_partialLeviTriple (B : R.RealCartanRootTriple h β)
    (hb : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (β Z).re = 0)
    (hc : ⁅C.compactDirection,B.positive⁆ = 0) :
    ⁅(C.partialLeviTriple hh Q hle hz).compactDirection,
      (B.partialLeviTriple hh Q hle hb).positive⁆ = 0 :=
  Subtype.ext (congrArg (fun Y : R.lieAlgebra => (Y : A)) hc)

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
