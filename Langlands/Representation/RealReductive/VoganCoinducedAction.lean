import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor

/-! # Lifting a compatible Lie action through coinduction -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
open Langlands.RealReductive Langlands.Automorphic
open scoped TensorProduct
open private isGKModule_restrict from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

universe u v u' v' w z
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q}

/-- Covariance for a bilinear operation of the pair module `F` on `V`. -/
def IsCovariantAction (F : ModuleRep.{u',v',z} Q) (V : ModuleRep.{u',v',w} Q)
    (a : F.Space →ₗ[ℂ] Module.End ℂ V.Space) : Prop :=
  (∀ k y x, V.groupAction k (a y x) = a (F.groupAction k y) (V.groupAction k x)) ∧
  ∀ X y x, V.lieAction X (a y x) = a (F.lieAction X y) x + a y (V.lieAction X x)

namespace IsRightAdjointValue
variable {W : ModuleRep.{u,v,w} P} {V : ModuleRep.{u',v',w} Q} {c : V.Space →ₗ[ℂ] W.Space}

/-- A family in the kernel of the counit whose span is stable vanishes. -/
theorem detects_family (h : IsRightAdjointValue i W V c) {ι : Type*} (f : ι → V.Space)
    (hc : ∀ j, c (f j) = 0)
    (hk : ∀ k j, V.groupAction k (f j) ∈ Submodule.span ℂ (Set.range f))
    (hl : ∀ X j, V.lieAction X (f j) ∈ Submodule.span ℂ (Set.range f))
    (j : ι) : f j = 0 := by
  let S := Submodule.span ℂ (Set.range f)
  have hs : PlaceComponent.IsStable V.groupAction V.lieAction S := by
    constructor
    · intro k
      suffices S ≤ S.comap (V.groupAction k) from fun _ hx => this hx
      exact Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact hk k a)
    · intro X
      suffices S ≤ S.comap (V.lieAction X) from fun _ hx => this hx
      exact Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact hl X a)
  have hker : S ≤ LinearMap.ker c := Submodule.span_le.mpr (by
    rintro _ ⟨a,rfl⟩; exact LinearMap.mem_ker.mpr (hc a))
  let T : ModuleRep.{u',v',w} Q :=
    { Space := S
      groupAction := PlaceComponent.restrictCompact hs
      lieAction := PlaceComponent.restrictLie hs
      isGKModule := isGKModule_restrict Q hs V.isGKModule }
  have hT : T.Intertwines V S.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have eq : S.subtype = (0 : T.Space →ₗ[ℂ] V.Space) :=
    (h.2.2.2 T 0 (by intros; simp) (by intros; simp)).unique
      ⟨hT,LinearMap.ext fun x => LinearMap.mem_ker.mp (hker x.prop)⟩
      ⟨intertwines_zero T V,LinearMap.comp_zero _⟩
  exact LinearMap.congr_fun eq ⟨f j,Submodule.subset_span (Set.mem_range_self j)⟩

variable {D : ModuleRep.{u,v,max z w} P} {U : ModuleRep.{u',v',max z w} Q}
  {e : U.Space →ₗ[ℂ] D.Space}

/-- Lift an operation by applying the adjunction on a tensor product. -/
theorem liftAction (h : IsRightAdjointValue i D U e) (F : ModuleRep.{u',v',z} Q)
    (h0 : ∀ γ X, Q.IsTangent γ X → γ 0 = 1)
    (a : F.Space →ₗ[ℂ] Module.End ℂ D.Space)
    (ha : IsCovariantAction (F.restrictAlong i h.1) D a) :
    ∃ b : F.Space →ₗ[ℂ] Module.End ℂ U.Space, IsCovariantAction F U b ∧
      ∀ y x, e (b y x) = a y (e x) := by
  let T := F.tensorProduct U h0
  let t : T.Space →ₗ[ℂ] D.Space := (TensorProduct.lift a).comp (e.lTensor F.Space)
  have ht (y : F.Space) (x : U.Space) : t (y ⊗ₜ[ℂ] x) = a y (e x) := rfl
  have hk (k : K) (p : T.Space) :
      t (T.groupAction (i.groupHom k) p) = D.groupAction k (t p) := by
    induction p using TensorProduct.inductionOn with
    | tmul y x =>
      change t (F.groupAction _ y ⊗ₜ[ℂ] U.groupAction (i.groupHom k) x) = _
      rw [ht,ht,h.2.1,ha.1]
      rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  have hl (X : L) (p : T.Space) :
      t (T.lieAction (i.lieHom X) p) = D.lieAction X (t p) := by
    induction p using TensorProduct.inductionOn with
    | tmul y x =>
      change t (F.lieAction _ y ⊗ₜ[ℂ] x + y ⊗ₜ[ℂ] U.lieAction (i.lieHom X) x) = _
      rw [map_add,ht,ht,ht,h.2.2.1,ha.2]
      rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  obtain ⟨g,⟨hg,hc⟩,_⟩ := h.2.2.2 T t hk hl
  refine ⟨TensorProduct.curry g, ⟨?_,?_⟩, fun y x => LinearMap.congr_fun hc (y ⊗ₜ[ℂ] x)⟩
  · intro k y x
    exact (hg.1 k (y ⊗ₜ[ℂ] x)).symm
  · intro X y x
    exact (hg.2 X (y ⊗ₜ[ℂ] x)).symm.trans (map_add g _ _)

variable {F : ModuleRep.{u',v',z} Q} {b : F.Space →ₗ[ℂ] Module.End ℂ V.Space}

/-- A lift satisfying covariance inherits the commutator identity from its coefficient. -/
theorem action_commutator (h : IsRightAdjointValue i W V c) (hb : IsCovariantAction F V b)
    (a : F.Space →ₗ[ℂ] Module.End ℂ W.Space) (he : ∀ y x, c (b y x) = a y (c x))
    (B : F.Space → F.Space → F.Space)
    (hK : ∀ k y z, F.groupAction k (B y z) = B (F.groupAction k y) (F.groupAction k z))
    (hL : ∀ X y z, F.lieAction X (B y z) = B (F.lieAction X y) z + B y (F.lieAction X z))
    (ha : ∀ y z x, a (B y z) x = a y (a z x) - a z (a y x)) (y z : F.Space) (x : V.Space) :
    b (B y z) x = b y (b z x) - b z (b y x) := by
  let f : F.Space × F.Space × V.Space → V.Space := fun ⟨y,z,x⟩ =>
    b (B y z) x - (b y (b z x) - b z (b y x))
  apply sub_eq_zero.mp
  refine h.detects_family f ?_ ?_ ?_ (y,z,x)
  · rintro ⟨y,z,x⟩
    simp only [f,map_sub,he,ha,sub_self]
  · rintro k ⟨y,z,x⟩
    apply Submodule.subset_span
    refine ⟨(F.groupAction k y,F.groupAction k z,V.groupAction k x),?_⟩
    simp only [f,map_sub,hb.1,hK]
  · rintro X ⟨y,z,x⟩
    have hm (p) : f p ∈ Submodule.span ℂ (Set.range f) :=
      Submodule.subset_span (Set.mem_range_self p)
    have eq : V.lieAction X (f (y,z,x)) = f (F.lieAction X y,z,x) +
        f (y,F.lieAction X z,x) + f (y,z,V.lieAction X x) := by
      simp only [f,map_sub,hb.2,hL,map_add,LinearMap.add_apply]
      abel
    rw [eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hm (F.lieAction X y,z,x))
      (hm (y,F.lieAction X z,x))) (hm (y,z,V.lieAction X x))

/-- A map into the coinduced module respects the operation as soon as its
composite with the counit does. -/
theorem action_intertwines (h : IsRightAdjointValue i W V c) (hb : IsCovariantAction F V b)
    {T : ModuleRep.{u',v',w} Q} {d : F.Space →ₗ[ℂ] Module.End ℂ T.Space}
    (hd : IsCovariantAction F T d) {g : T.Space →ₗ[ℂ] V.Space} (hg : T.Intertwines V g)
    (hc : ∀ y x, c (g (d y x)) = c (b y (g x))) (y : F.Space) (x : T.Space) :
    g (d y x) = b y (g x) := by
  let f : F.Space × T.Space → V.Space := fun ⟨y,x⟩ => g (d y x) - b y (g x)
  have hgK (k x) : V.groupAction k (g x) = g (T.groupAction k x) := (hg.1 k x).symm
  have hgL (X x) : V.lieAction X (g x) = g (T.lieAction X x) := (hg.2 X x).symm
  apply sub_eq_zero.mp
  refine h.detects_family f ?_ ?_ ?_ (y,x)
  · rintro ⟨y,x⟩
    simp only [f,map_sub,hc,sub_self]
  · rintro k ⟨y,x⟩
    apply Submodule.subset_span
    refine ⟨(F.groupAction k y,T.groupAction k x),?_⟩
    simp only [f,map_sub,hb.1,hgK,hd.1]
  · rintro X ⟨y,x⟩
    have hm (p) : f p ∈ Submodule.span ℂ (Set.range f) :=
      Submodule.subset_span (Set.mem_range_self p)
    have eq : V.lieAction X (f (y,x)) = f (F.lieAction X y,x) + f (y,T.lieAction X x) := by
      simp only [f,map_sub,hb.2,hgL,hd.2,map_add]
      abel
    rw [eq]
    exact Submodule.add_mem _ (hm (F.lieAction X y,x)) (hm (y,T.lieAction X x))

end IsRightAdjointValue
end Langlands.Archimedean.HarishChandraPair.ModuleRep
