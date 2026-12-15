import Langlands.Representation.RealReductive.Vogan.DerivedComparison

/-! # Finite biproducts of pair modules -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep

universe u v u' v' w t
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {ι : Type t} [Fintype ι]

/-- Projections and inclusions realizing a finite direct sum of modules of a pair. -/
structure Biproduct (X : ModuleRep.{u,v,w} P) (Y : ι → ModuleRep.{u,v,w} P) where
  j : ∀ a, (Y a).Space →ₗ[ℂ] X.Space
  p : ∀ a, X.Space →ₗ[ℂ] (Y a).Space
  hj : ∀ a, (Y a).Intertwines X (j a)
  hp : ∀ a, X.Intertwines (Y a) (p a)
  diag : ∀ a, (p a).comp (j a) = LinearMap.id
  off : ∀ a b, a ≠ b → (p a).comp (j b) = 0
  total : ∑ a, (j a).comp (p a) = LinearMap.id

namespace Biproduct
variable {X : ModuleRep.{u,v,w} P} {Y : ι → ModuleRep.{u,v,w} P}

theorem of_bijective (j : ∀ a, (Y a).Space →ₗ[ℂ] X.Space)
    (hj : ∀ a, (Y a).Intertwines X (j a))
    (hb : Function.Bijective (fun x : ∀ a, (Y a).Space => ∑ a, j a (x a))) :
    Nonempty (Biproduct X Y) := by
  classical
  let e : (∀ a, (Y a).Space) ≃ₗ[ℂ] X.Space := LinearEquiv.ofBijective
    { toFun := fun x => ∑ a, j a (x a)
      map_add' := by intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
    hb
  have he (a : ι) (x : (Y a).Space) : e (Pi.single a x) = j a x := by
    change ∑ b, j b ((Pi.single a x : ∀ b, (Y b).Space) b) = j a x
    rw [Finset.sum_eq_single a,Pi.single_eq_same]
    · exact fun b _ hba => by rw [Pi.single_eq_of_ne hba,map_zero]
    · simp
  have act (f : Module.End ℂ X.Space) (g : ∀ a, Module.End ℂ (Y a).Space)
      (h : ∀ a x, j a (g a x) = f (j a x)) (x : X.Space) :
      e.symm (f x) = fun a => g a (e.symm x a) := by
    apply e.injective
    rw [e.apply_symm_apply]
    have hx := e.apply_symm_apply x
    change ∑ a, j a (e.symm x a) = x at hx
    change f x = ∑ a, j a (g a (e.symm x a))
    simp_rw [h,← map_sum,hx]
  refine ⟨j,fun a => (LinearMap.proj a).comp e.symm.toLinearMap,hj,fun a => ⟨?_,?_⟩,?_,?_,?_⟩
  · exact fun k x => congrFun (act (X.groupAction k) (fun b => (Y b).groupAction k)
      (fun b => (hj b).1 k) x) a
  · exact fun z x => congrFun (act (X.lieAction z) (fun b => (Y b).lieAction z)
      (fun b => (hj b).2 z) x) a
  · intro a
    ext x
    change e.symm (j a x) a = x
    rw [← he,e.symm_apply_apply,Pi.single_eq_same]
  · intro a b hab
    ext x
    change e.symm (j b x) a = 0
    rw [← he,e.symm_apply_apply,Pi.single_eq_of_ne hab]
  · ext x
    rw [LinearMap.sum_apply]
    exact e.apply_symm_apply x

theorem bijective (B : Biproduct X Y) :
    Function.Bijective (fun x : ∀ a, (Y a).Space => ∑ a, B.j a (x a)) := by
  have hp (a : ι) (x : ∀ b, (Y b).Space) : B.p a (∑ b, B.j b (x b)) = x a := by
    rw [map_sum,Finset.sum_eq_single a]
    · exact DFunLike.congr_fun (B.diag a) (x a)
    · exact fun b _ hba => DFunLike.congr_fun (B.off a b (Ne.symm hba)) (x b)
    · simp
  constructor
  · intro x y h
    exact funext fun a => (hp a x).symm.trans ((congrArg (B.p a) h).trans (hp a y))
  · intro x
    refine ⟨fun a => B.p a x,?_⟩
    have h := DFunLike.congr_fun B.total x
    rw [LinearMap.sum_apply] at h
    exact h

variable {i : P.RelativePairHom Q} {H : ModuleRep.{u',v',w} Q}
  {M : ι → ModuleRep.{u',v',w} Q}

private theorem lift {Z : ModuleRep.{u,v,w} P} {N : ModuleRep.{u',v',w} Q}
    {c : H.Space →ₗ[ℂ] X.Space} {d : N.Space →ₗ[ℂ] Z.Space}
    (hc : IsRightAdjointValue i X H c) (hd : IsRightAdjointValue i Z N d)
    {r : X.Space →ₗ[ℂ] Z.Space} (hr : X.Intertwines Z r) :
    ∃ s : H.Space →ₗ[ℂ] N.Space, H.Intertwines N s ∧ d.comp s = r.comp c :=
  (hd.2.2.2 H (r.comp c) (fun k x => by simp only [LinearMap.comp_apply,hc.2.1,hr.1]; rfl)
    (fun z x => by simp only [LinearMap.comp_apply,hc.2.2.1,hr.2]; rfl)).exists

private theorem cancel {Z : ModuleRep.{u',v',w} Q} {c : H.Space →ₗ[ℂ] X.Space}
    (hc : IsRightAdjointValue i X H c) {r s : Z.Space →ₗ[ℂ] H.Space}
    (hr : Z.Intertwines H r) (hs : Z.Intertwines H s) (h : c.comp r = c.comp s) : r = s :=
  (hc.2.2.2 Z (c.comp s) (fun k x => by
      change c (s (Z.groupAction _ x)) = _
      rw [hs.1]; exact hc.2.1 k _)
    (fun z x => by
      change c (s (Z.lieAction _ x)) = _
      rw [hs.2]; exact hc.2.2.1 z _)).unique ⟨hr,h⟩ ⟨hs,rfl⟩

/-- The counit universal property carries the biproduct identities to the coinduced modules. -/
theorem rightAdjoint (B : Biproduct X Y) {c : H.Space →ₗ[ℂ] X.Space}
    {d : ∀ a, (M a).Space →ₗ[ℂ] (Y a).Space}
    (hc : IsRightAdjointValue i X H c) (hd : ∀ a, IsRightAdjointValue i (Y a) (M a) (d a)) :
    Nonempty (Biproduct H M) := by
  choose j hj ej using fun a => lift (hd a) hc (B.hj a)
  choose p hp ep using fun a => lift hc (hd a) (B.hp a)
  refine ⟨j,p,hj,hp,fun a => ?_,fun a b hab => ?_,?_⟩
  · apply cancel (hd a) ((hp a).comp (hj a)) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    rw [← LinearMap.comp_assoc,ep,LinearMap.comp_assoc,ej,← LinearMap.comp_assoc,B.diag]
    rfl
  · apply cancel (hd a) ((hp a).comp (hj b)) (intertwines_zero _ _)
    rw [← LinearMap.comp_assoc,ep,LinearMap.comp_assoc,ej,← LinearMap.comp_assoc,B.off _ _ hab]
    simp
  · have ht : H.Intertwines H (∑ a, (j a).comp (p a)) := by
      constructor
      · intro k x
        simp only [LinearMap.sum_apply,map_sum]
        exact Finset.sum_congr rfl fun a _ => ((hj a).comp (hp a)).1 k x
      · intro z x
        simp only [LinearMap.sum_apply,map_sum]
        exact Finset.sum_congr rfl fun a _ => ((hj a).comp (hp a)).2 z x
    apply cancel hc ht ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    ext x
    have h := DFunLike.congr_fun B.total (c x)
    rw [LinearMap.sum_apply] at h
    simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum,LinearMap.id_apply]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
    exact (DFunLike.congr_fun (ej a) (p a x)).trans (congrArg (B.j a) (DFunLike.congr_fun (ep a) x))

end Biproduct
end Langlands.Archimedean.HarishChandraPair.ModuleRep
