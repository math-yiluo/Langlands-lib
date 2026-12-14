import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Langlands.Algebra.FiniteGroupLikeProjection
import Langlands.GroupScheme.AffineHomImageHopfAdapter
import Langlands.GroupScheme.IntegralModel.FiniteIndexEnlargement.SubHopf
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # The complement of the group-like projection -/

noncomputable section

namespace Langlands.FiniteFrobenius

open GroupScheme.Cartier.FiniteDual WithConv
open GroupScheme.IntegralModel.FiniteIndexEnlargement.SubHopf
open scoped TensorProduct

universe u

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

private theorem anti_map {B : Type u} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (x : A) :
    HopfAlgebra.antipode k (f x) = f (HopfAlgebra.antipode k x) :=
  GroupScheme.AffineHomImageHopfAdapter.map_antipode (CommHopfAlgCat.ofHom f) x

section Image

variable (f : A →ₐc[k] A)

local notation "U" => f.toAlgHom.range
local notation "r" => f.toAlgHom.rangeRestrict

theorem comul_image (x : U) : Coalgebra.comul (R := k) x.val ∈ LinearMap.range (ι₂ U) := by
  obtain ⟨y,hy⟩ := x.property
  refine ⟨TensorProduct.map (r).toLinearMap (r).toLinearMap (Coalgebra.comul y), ?_⟩
  rw [← hy]
  exact (congrArg (fun m => m (Coalgebra.comul (R := k) y))
    (TensorProduct.map_comp (U).val.toLinearMap (U).val.toLinearMap
      (r).toLinearMap (r).toLinearMap)).symm.trans (DFunLike.congr_fun f.map_comp_comul y)

theorem antipode_image (x : U) : HopfAlgebra.antipode k x.val ∈ U := by
  obtain ⟨y,hy⟩ := x.property
  rw [← hy]
  exact ⟨_, (anti_map f y).symm⟩

/-- The Hopf structure on the range of a bialgebra endomorphism. -/
abbrev imageHopf : HopfAlgebra k U :=
  hopfAlgebra U (comul_image f) (antipode_image f)

attribute [local instance] imageHopf

/-- Inclusion of the image. -/
def imageInclusion : U →ₐc[k] A := valBialgHom U (comul_image f) (antipode_image f)

/-- Corestriction to the image. -/
def imageMap : A →ₐc[k] U := by
  refine BialgHom.ofAlgHom r (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
  · exact DFunLike.congr_fun f.counit_comp x
  · apply ι₂_injective U
    change ι₂ U (TensorProduct.map (r).toLinearMap (r).toLinearMap (Coalgebra.comul x)) =
      ι₂ U (comulLin U (comul_image f) (r x))
    rw [ι₂_comulLin]
    exact (congrArg (fun m => m (Coalgebra.comul (R := k) x))
      (TensorProduct.map_comp (U).val.toLinearMap (U).val.toLinearMap
        (r).toLinearMap (r).toLinearMap)).symm.trans (DFunLike.congr_fun f.map_comp_comul x)

end Image

variable (k A) [Coalgebra.IsCocomm k A]

/-- The antipode is a bialgebra map by its naturality for the counit and coproduct. -/
def antipodeHom : A →ₐc[k] A :=
  BialgHom.ofAlgHom (HopfAlgebra.antipodeAlgHom k A)
    (AlgHom.ext fun x => (anti_map (Bialgebra.counitBialgHom k A) x).symm)
    (AlgHom.ext fun x => anti_map (Bialgebra.comulBialgHom k A) x)

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [Module.Finite k A]

local notation "P" => groupLikeProjection p k A

/-- The convolution quotient of the identity by the group-like projection. -/
def complement : A →ₐc[k] A :=
  (toConv (BialgHom.id k A) * toConv ((P).comp (antipodeHom k A))).ofConv

local notation "Q" => complement k A p

theorem complement_mul : toConv (Q).toAlgHom * toConv (P).toAlgHom = toConv (AlgHom.id k A) := by
  change toConv (AlgHom.id k A) * (toConv (P).toAlgHom)⁻¹ * toConv (P).toAlgHom = _
  rw [inv_mul_cancel_right]

theorem complement_apply (u : GroupLike k A) : Q u.val = 1 := by
  have h := congrArg (fun f : WithConv (A →ₐ[k] A) => f u.val) (complement_mul k A p)
  change (toConv (Q).toAlgHom * toConv (P).toAlgHom) u.val = u.val at h
  rw [AlgHom.convMul_apply, u.isGroupLikeElem_val.comul_eq_tmul_self] at h
  change Q u.val * P u.val = u.val at h
  rw [groupLikeProjection_apply] at h
  exact u.isGroupLikeElem_val.isUnit.mul_right_cancel (h.trans (one_mul _).symm)

attribute [local instance] imageHopf

/-- Over an algebraically closed field the dual augmentation ideal of the
complementary image consists of nilpotents. -/
theorem complement_dual_nil [IsAlgClosed k]
    (ξ : Dual k (Q).toAlgHom.range) (hξ : ξ 1 = 0) : IsNilpotent ξ := by
  let r := imageMap Q
  have hr : Function.Surjective r := (Q).toAlgHom.rangeRestrict_surjective
  have hi : Function.Injective (dualBialgHom r) := by
    intro a b h
    apply ofConv_injective
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hr y
    exact congrArg (fun t : Dual k A => t x) h
  have hz : IsNilpotent (dualBialgHom r ξ) := by
    apply nilpotent_of_groupLike k A
    intro u
    have he : r u.val = 1 := Subtype.ext (complement_apply k A p u)
    rw [dualBialgHom_apply, he, hξ]
  obtain ⟨n,hn⟩ := hz
  exact ⟨n,hi (by rw [map_pow,hn,map_zero])⟩

end Langlands.FiniteFrobenius
