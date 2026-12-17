import Langlands.Representation.RealReductive.VoganLieBoundSpan
import Langlands.Representation.RealReductive.VoganLieCompact
import Langlands.Representation.RealReductive.VoganCompactProjection

/-! # Compact types satisfying the grading bound -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair VoganLieResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r q u v w

namespace VoganLieResolution

theorem gradingSubspace_project {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q]
    {L : Type u} [LieRing L] [LieAlgebra ℂ L] {j : Q →ₗ⁅ℂ⁆ L}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V}
    (p : Module.End ℂ V) (hp : ∀ v, p (p v) = p v) (he : ∀ x v, p (τ x v) = τ x (p v))
    (hl : LocallyFinite τ) {v : V} (hv : v ∈ gradingSubspace.{k,r} j τ) :
    p v ∈ gradingSubspace.{k,r} j τ := by
  let T := (2 : ℂ) • p - LinearMap.id
  have ht (w : V) : T w = (2 : ℂ) • p w - w := rfl
  have hi : Function.Involutive T := by
    intro w
    rw [ht,ht,map_sub,map_smul,hp,two_smul ℂ (p w),add_sub_cancel_right,← two_smul ℂ (p w),sub_sub_cancel]
  let e : V ≃ₗ[ℂ] V := { T with invFun := T, left_inv := hi, right_inv := hi }
  have h : ∀ x w, e (τ x w) = τ x (e w) := by
    intro x w
    change T (τ x w) = τ x (T w)
    rw [ht,ht,he,map_sub,map_smul]
  have hm := gradingSubspace_map (j := j) LieEquiv.refl LieEquiv.refl e (fun _ => rfl) h hl hv
  change T v ∈ gradingSubspace.{k,r} j τ at hm
  rw [ht,Submodule.sub_mem_iff_left _ hv,Submodule.smul_mem_iff _ (two_ne_zero' ℂ)] at hm
  exact hm

private def actionEquiv {K : Type v} [Group K] {V : Type w} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ K V) (k : K) : V ≃ₗ[ℂ] V where
  toLinearMap := σ k
  invFun := σ k⁻¹
  left_inv v := by change (σ k⁻¹ * σ k) v = v; rw [← map_mul,inv_mul_cancel,map_one]; rfl
  right_inv v := by change (σ k * σ k⁻¹) v = v; rw [← map_mul,mul_inv_cancel,map_one]; rfl

private def adjointEquiv {K : Type v} [Group K] [TopologicalSpace K]
    {L : Type u} [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L) (k : K) :
    L ≃ₗ⁅ℂ⁆ L :=
  { actionEquiv P.ad k with map_lie' := P.ad_lie k _ _ }

end VoganLieResolution

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (X : ModuleRep.{v,u,w} R.harishChandraPair)

/-- The grading bound on the whole space of a compact type. -/
def VoganCompactType.MeetsGradingBound (μ : VoganCompactType.{u,v,w} R) : Prop :=
  HasGradingBound.{k,r} R.kAlgebra.incl μ.module.lieAction ⊤

namespace VoganLieResolution

local notation "τ" => X.lieAction.comp R.kAlgebra.incl

private theorem local_finite : LocallyFinite (τ) :=
  compact_locallyFinite R.harishChandraPair_isCompatible X.isGKModule

theorem gradingSubspace_group (g : R.maximalCompact) {v : X.Space}
    (hv : v ∈ gradingSubspace.{k,r} R.kAlgebra.incl (τ)) :
    X.groupAction g v ∈ gradingSubspace.{k,r} R.kAlgebra.incl (τ) :=
  gradingSubspace_map (j := R.kAlgebra.incl) (adjointEquiv R.compactPair g) (adjointEquiv R.harishChandraPair g)
    (actionEquiv X.groupAction g) (fun _ => rfl) (fun x w => by exact X.isGKModule.2.2.2 g x.val w)
    (local_finite X) hv

/-- A nonzero invariant subspace with the bound detects an occurring compact
    type satisfying it, including when the maximal compact is disconnected. -/
theorem exists_compactType_of_gradingBound {D : Submodule ℂ X.Space} (hn : D ≠ ⊥)
    (hs : ∀ x, ∀ v ∈ D, (τ) x v ∈ D) (hb : HasGradingBound.{k,r} R.kAlgebra.incl (τ) D) :
    ∃ μ : VoganCompactType.{u,v,0} R, μ.MeetsGradingBound.{k,r} ∧ μ.OccursIn X := by
  obtain ⟨v,hv,hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨μ,e,he⟩ := VoganCompactType.exists_projection X v hvn
  let U := gradingSubspace.{k,r} R.kAlgebra.incl (τ)
  let W := U.comap e.incl.toLinearMap
  have hw : e.proj v ∈ W := by
    let p := e.incl.toLinearMap.comp e.proj.toLinearMap
    have hp (w : X.Space) : p (p w) = p w := congrArg e.incl (e.left_inv (e.proj w))
    have heq (x : R.kAlgebra) (w : X.Space) : p ((τ) x w) = (τ) x (p w) := by
      change e.incl (e.proj (X.lieAction x.val w)) = X.lieAction x.val (e.incl (e.proj w))
      rw [μ.projection_lie X,μ.intertwiner_lie X]
    exact gradingSubspace_project p hp heq (local_finite X) (hb.le hs hv)
  have hW : W = ⊤ := by
    refine (μ.irreducible.2 W ?_ ?_).resolve_left (fun h => he (by rw [h] at hw; exact hw))
    · intro g w h
      change e.incl (μ.module.groupAction g w) ∈ U
      rw [e.incl.isIntertwining]
      exact gradingSubspace_group X g h
    · intro x w h
      change e.incl (μ.module.lieAction x w) ∈ U
      rw [μ.intertwiner_lie X]
      exact gradingSubspace_stable x h
  have hi := e.left_inv.injective
  refine ⟨μ,?_,e.incl,?_⟩
  · intro x hd _ _ _ _ hq _ _ _ _ hL y _ hy z hz
    have hm : y ∈ W := hW ▸ Submodule.mem_top
    refine gradingSubspace_bound (local_finite X) x hd hq hL (e.incl y) hm
      ((map_ne_zero_iff _ hi).mpr hy) z ?_
    change X.lieAction x.val (e.incl y) = z • e.incl y
    rw [← μ.intertwiner_lie X,hz,map_smul]
  · intro h
    have hg := e.left_inv (e.proj v)
    rw [h] at hg
    exact he (hg.symm.trans (map_zero e.proj))

end VoganLieResolution
end Langlands.RealReductive
