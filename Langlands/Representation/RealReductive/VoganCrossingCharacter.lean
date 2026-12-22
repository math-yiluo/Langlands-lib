import Langlands.Representation.RealReductive.VoganCompactCrossing
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.AdmissibleCenterFinite

/-! # Compact Cartan characters at a crossing -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Module
universe u v

private theorem det_add_line {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {M N : Submodule ℂ V} {x : V} (hn : x ∉ M) (he : N = M ⊔ (ℂ ∙ x))
    (f : Module.End ℂ V) (g : Module.End ℂ M) (j : Module.End ℂ N)
    (hg : ∀ y, (g y : V) = f y) (hj : ∀ y, (j y : V) = f y)
    {c : ℂ} (hx : f x = c • x) : LinearMap.det j = LinearMap.det g * c := by
  let a : (M × ℂ) →ₗ[ℂ] N :=
    { toFun := fun z => ⟨z.1.val + z.2 • x,by
        rw [he]
        exact Submodule.mem_sup.mpr ⟨_,z.1.2,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩⟩
      map_add' := fun z w => Subtype.ext (by
        change z.1.val+w.1.val+(z.2+w.2) • x = _
        rw [add_smul,add_add_add_comm]; rfl)
      map_smul' := fun t z => Subtype.ext (by
        change t • z.1.val+(t*z.2) • x = t • (z.1.val+z.2 • x)
        rw [smul_add,smul_smul]) }
  have hb : Function.Bijective a := by
    constructor
    · apply (injective_iff_map_eq_zero a).mpr
      rintro ⟨y,t⟩ ht
      have h : y.val + t • x = 0 := congrArg Subtype.val ht
      have ht' : t = 0 := by
        by_contra hnz
        have hm : t • x ∈ M := by rw [eq_neg_of_add_eq_zero_right h]; exact M.neg_mem y.2
        exact hn ((M.smul_mem_iff hnz).mp hm)
      rw [ht',zero_smul,add_zero] at h
      exact Prod.ext (Subtype.ext h) ht'
    · rintro ⟨y,hy⟩
      rw [he] at hy
      obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨(⟨z,hz⟩,t),rfl⟩
  let e := LinearEquiv.ofBijective a hb
  let d := g.prodMap (c • (LinearMap.id : Module.End ℂ ℂ))
  have hj' : j = e.toLinearMap.comp (d.comp e.symm.toLinearMap) := by
    ext1 y
    obtain ⟨⟨z,t⟩,rfl⟩ := e.surjective y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
      e.symm_apply_apply]
    apply Subtype.ext
    rw [hj]
    change f (z.val+t • x) = (g z : V) + (c*t) • x
    rw [map_add,map_smul,hx,hg,smul_smul,mul_comm]
  rw [hj',LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul,finrank_self,pow_one,
    LinearMap.det_id,mul_one]

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan
variable (C : VoganCartan R)
local notation "W" => Module.Dual ℂ C.complexLie
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan
local notation "T" => C.compactSubgroup

/-- Restriction of the compact Cartan to the zero group. -/
def toZeroCartan : (T) →* R.cartanSubgroup C.lie where
  toFun t := ⟨⟨t,R.maximalCompact_le_zeroGroup t.2.2⟩,t.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Root character on the compact subgroup of the Cartan. -/
def compactRootCharacter (α : W) : (T) →* ℂˣ :=
  (R.cartanRootCharacter C.lie (C.restrictWeight α)).comp C.toZeroCartan

theorem continuous_compactRootCharacter (α : W) : Continuous (C.compactRootCharacter α) :=
  (R.continuous_cartanRootCharacter C.lie _).comp
    ((continuous_subtype_val.subtype_mk _).subtype_mk _)

theorem adjoint_rootVector {α : W} (ha : C.IsRoot α) (t : T) {Y : L} (hy : Y ∈ C.rootSpace α) :
    R.complexAdjoint (t : G) Y = (C.compactRootCharacter α t : ℂ) • Y := by
  rw [C.rootSpace_eq] at hy
  exact R.complexAdjoint_eq_smul_of_mem_cartanRootSpace C.thetaStable ((C.isRoot_iff _).mp ha)
    (C.toZeroCartan t) hy

theorem adjoint_compactVector {α : W} (ha : C.IsRoot α) (t : T) {Y : L} (hy : Y ∈ C.rootSpace α) :
    R.complexAdjoint (t : G) (Y + θ Y) = (C.compactRootCharacter α t : ℂ) • (Y + θ Y) := by
  have ht := congrArg (θ) (C.adjoint_rootVector ha t hy)
  rw [R.complexLieCartan_adjoint,(R.mem_maximalCompact _).mp t.2.2,map_smul] at ht
  rw [map_add,ht,C.adjoint_rootVector ha t hy,smul_add]

theorem adjoint_rootSum {S : Set W} (t : T) {Y : L} (hy : Y ∈ C.rootSum S) :
    R.complexAdjoint (t : G) Y ∈ C.rootSum S := by
  suffices C.rootSum S ≤ (C.rootSum S).comap (R.complexAdjoint (t : G)).toLinearMap from this hy
  refine C.rootSum_le fun α ha X hx => C.rootSpace_le_sum ha ?_
  rw [C.rootSpace_eq] at hx ⊢
  exact complexAdjoint_mem_cartanRootSpace (C.toZeroCartan t) hx

theorem adjoint_compactRootSum {S : Set W} (t : T) (Y : L) (hy : Y ∈ C.compactRootSum S) :
    R.complexAdjoint (t : G) Y ∈ C.compactRootSum S := by
  refine ⟨C.adjoint_rootSum t hy.1,?_⟩
  have hk := R.pairAdjoint_mem_kAlgebra ⟨t,t.2.2⟩ hy.2
  rw [pairAdjoint_eq_complexAdjoint] at hk
  exact hk

/-- Compact Cartan action on the compact part of a root sum. -/
def compactRootAction (S : Set W) : (T) →* Module.End ℂ (C.compactRootSum S) where
  toFun t := (R.complexAdjoint (t : G)).toLinearMap.restrict (C.adjoint_compactRootSum t)
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp; rfl

/-- The determinant twist for the compact part of a root sum. -/
def compactRootDet (S : Set W) : (T) →* ℂˣ := (LinearMap.det.comp (C.compactRootAction S)).toHomUnits

end VoganCartan

namespace VoganCharacterData
variable (γ : VoganCharacterData R)
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "C" => γ.cartan

/-- The compact character on the inducing line for a choice of positive system. -/
def polarizationCharacter (S : Set W) : γ.cartan.compactSubgroup →* ℂˣ :=
  γ.compactCharacter * (C).compactRootDet S

theorem polarizationCharacter_cross {S : Set W} (h : γ.rootArrangement.Chamber S)
    {α : W} (ha : α ∈ S) (ht : -(C).thetaWeight α ∈ S \ {α}) (t : (C).compactSubgroup) :
    (γ.polarizationCharacter (RootArrangement.cross S α) t : ℂ) =
    (γ.polarizationCharacter S t : ℂ) * ((C).compactRootCharacter (-α) t : ℂ) := by
  have hr : (C).IsRoot α := h.subset ha
  obtain ⟨F,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.neg.2
  obtain ⟨he,hn⟩ := γ.compactRootSum_cross h ha ht hf hne
  have hd := det_add_line (M := (C).compactRootSum S) (x := F + R.complexLieCartan F)
    (fun hy => hn hy.1) he (R.complexAdjoint (t : G)).toLinearMap
    ((C).compactRootAction S t) ((C).compactRootAction (RootArrangement.cross S α) t)
    (fun _ => rfl) (fun _ => rfl) ((C).adjoint_compactVector hr.neg t hf)
  change (γ.compactCharacter t : ℂ) * LinearMap.det ((C).compactRootAction _ t) =
    (γ.compactCharacter t : ℂ) * LinearMap.det ((C).compactRootAction S t) * _
  rw [hd,mul_assoc]

end VoganCharacterData
end Langlands.RealReductive
