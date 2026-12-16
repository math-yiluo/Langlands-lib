import Langlands.Representation.RealReductive.VoganLieEigenbasis
import Langlands.Algebra.HarishChandra.BorelIndependence

/-! # A weight basis adapted to a symmetric pair -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Langlands.Algebra.LieWeightProjection LieModule
universe q u i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i}

/-- Extend the weight basis of the smaller algebra by weight vectors whose
pairwise brackets are in the smaller algebra. -/
structure SymmetricWeightBasis (j : Q →ₗ⁅ℂ⁆ L) (B : WeightBasis H) (J : Type i) where
  split : IsSplitCartan H
  b : Module.Basis (Fin B.n ⊕ J) ℂ L
  left : ∀ a, b (.inl a) = j (B.b a)
  w : J → Module.Dual ℂ H
  right : ∀ (t : H) a, ⁅j t,b (.inr a)⁆ = w a t • b (.inr a)
  bracket : ∀ a c, ∃ z : Q, ⁅b (.inr a),b (.inr c)⁆ = j z

namespace SymmetricWeightBasis
variable (S : SymmetricWeightBasis j B J)
local notation "I" => Fin B.n ⊕ J

/-- The weights of the whole algebra, with multiplicities. -/
def weight : I → Module.Dual ℂ H := Sum.elim B.w S.w

theorem eigen (t : H) (a : I) : ⁅j t,S.b a⁆ = S.weight a t • S.b a := by
  cases a with
  | inl a =>
    rw [S.left,← LieHom.map_lie,show ⁅(t : Q),B.b a⁆ = B.w a t • B.b a from
      (LieModule.mem_weightSpace _ _).mp (B.mem a) t,map_smul]
    rfl
  | inr a => exact S.right t a

theorem realAdBasis (t : H) (ht : ∀ a, (S.weight a t).im = 0) :
    IsRealAdBasis (j t) S.b (fun a => (S.weight a t).re) := by
  intro a
  rw [S.eigen,show S.weight a t = ((S.weight a t).re : ℂ) from Complex.ext rfl (ht a)]

theorem eigen_coord (t : H) (a : I) (z : L) :
    S.b.coord a ⁅j t,z⁆ = S.weight a t * S.b.coord a z := by
  have he : S.b.coord a ∘ₗ LieAlgebra.ad ℂ L (j t) = S.weight a t • S.b.coord a := by
    refine S.b.ext fun c => ?_
    change S.b.coord a ⁅j t,S.b c⁆ = S.weight a t • S.b.coord a (S.b c)
    rw [S.eigen,map_smul]
    obtain rfl | hc := eq_or_ne a c
    · rfl
    · simp [Module.Basis.coord_apply,Module.Basis.repr_self,hc]
  exact LinearMap.congr_fun he z

/-- Weight addition detected by a nonzero bracket coordinate. -/
theorem bracket_weight (a c k : I) (hk : S.b.coord k ⁅S.b a,S.b c⁆ ≠ 0) (t : H) :
    S.weight k t = S.weight a t + S.weight c t := by
  apply mul_right_cancel₀ hk
  rw [← S.eigen_coord,leibniz_lie,S.eigen,S.eigen,smul_lie,lie_smul,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,add_mul]

theorem coord_right_image (k : J) (z : Q) : S.b.coord (.inr k) (j z) = 0 := by
  have he : S.b.coord (.inr k) ∘ₗ j.toLinearMap = 0 := by
    refine B.b.ext fun a => ?_
    change S.b.coord (.inr k) (j (B.b a)) = 0
    rw [← S.left]
    simp [Module.Basis.coord_apply,Module.Basis.repr_self]
  exact LinearMap.congr_fun he z

include S in
theorem zero_mem (a : Fin B.n) (ha : B.w a = 0) : B.b a ∈ H := by
  change B.b a ∈ H.toSubmodule
  rw [← S.split.weightSpace_zero]
  have hm := B.mem a
  rw [ha] at hm
  exact hm

open Classical in
/-- Projection onto the Cartan along the nonzero root spaces of the smaller
algebra and the whole complementary summand. -/
def proj : L →ₗ[ℂ] H :=
  S.b.constr ℂ (Sum.elim (fun a => if h : B.w a = 0 then ⟨B.b a,S.zero_mem a h⟩ else 0)
    (fun _ => 0))

theorem proj_zero_weight (a : Fin B.n) (ha : B.w a = 0) :
    S.proj (S.b (.inl a)) = ⟨B.b a,S.zero_mem a ha⟩ := by
  simp [proj,ha]

theorem proj_right (k : J) : S.proj (S.b (.inr k)) = 0 := by simp [proj]

theorem proj_ne_zero_weight (a : I) (ha : S.weight a ≠ 0) : S.proj (S.b a) = 0 := by
  cases a with
  | inl a =>
    change B.w a ≠ 0 at ha
    simp [proj,ha]
  | inr a => exact S.proj_right a

theorem proj_cartan (t : H) : S.proj (j t) = t := by
  have ht : (t : Q) ∈ LieModule.weightSpace Q (0 : H → ℂ) := by
    change (t : Q) ∈ (LieModule.weightSpace Q (0 : H → ℂ) : Submodule ℂ Q)
    rw [S.split.weightSpace_zero]
    exact t.property
  apply Subtype.ext
  change H.subtype (S.proj (j t)) = (t : Q)
  generalize hv : (t : Q) = v at *
  rw [← B.b.linearCombination_repr v,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : B.w a = 0 := LinearMap.coe_injective
    (weight_eq_of_basis_repr_ne_zero B.b (fun a => ⇑(B.w a)) B.mem ht (Finsupp.mem_support_iff.mp ha))
  rw [map_smul,map_smul,map_smul,← S.left,S.proj_zero_weight a hw]
  rfl

theorem proj_opposite {Y : H} {z : Q} (hz : z ∈ positiveRootSubmodule H (-Y)) :
    S.proj (j z) = 0 := by
  rw [positiveRootSubmodule_eq_span B.b (fun a => ⇑(B.w a)) B.mem] at hz
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,ha,rfl⟩ := hu
    rw [← S.left]
    apply S.proj_ne_zero_weight
    change 0 < (B.w a (-Y)).re at ha
    change B.w a ≠ 0
    intro he
    simp [he] at ha
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul t x _ hx => simp [hx]

end SymmetricWeightBasis
end Langlands.RealReductive.VoganLieResolution
