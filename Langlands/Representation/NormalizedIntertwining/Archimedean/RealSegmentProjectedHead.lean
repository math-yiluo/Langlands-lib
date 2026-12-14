import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedSubquotient
import Langlands.Representation.KFiniteDual

/-! # A simple head in the retained central summand -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic UniversalEnvelopingAlgebra
open scoped _root_.MonoidAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
variable {Y L A H W : ModuleRep.{0,0,0} (glReal n).harishChandraPair}

/-- The submodule contains every copy of a compact representation occurring in it.
A multiplicity-one compact type suffices. -/
def RealSegmentIsotypicWitness (i : L.Space →ₗ[ℂ] A.Space) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ (glReal n).maximalCompact V)
    (j : V →ₗ[ℂ] L.Space), (∃ v, j v ≠ 0) ∧
    (∀ k v, j (ρ k v) = L.groupAction k (j v)) ∧
    ∀ f : V →ₗ[ℂ] A.Space, (∀ k v, f (ρ k v) = A.groupAction k (f v)) →
      LinearMap.range f ≤ LinearMap.range i

/-- Every proper invariant subspace lies in the kernel of the quotient. -/
def RealSegmentHeadMap (π : Y.Space →ₗ[ℂ] L.Space) : Prop :=
  Y.Intertwines L π ∧ Function.Surjective π ∧
    ∀ U : Submodule ℂ Y.Space, (∀ k y, y ∈ U → Y.groupAction k y ∈ U) →
      (∀ X y, y ∈ U → Y.lieAction X y ∈ U) → U ≠ ⊤ → U ≤ LinearMap.ker π

private theorem compactSection (q : W.Space →ₗ[ℂ] Y.Space) (hq : W.Intertwines Y q)
    (hs : Function.Surjective q) :
    ∃ s : Y.Space →ₗ[ℂ] W.Space, (∀ k y, s (Y.groupAction k y) = W.groupAction k (s y)) ∧
      ∀ y, q (s y) = y := by
  let qK := q.intertwiningMap_of_isIntertwiningMap W.groupAction Y.groupAction hq.1
  let q' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ qK
  let : IsSemisimpleModule ℂ[(glReal n).maximalCompact] W.groupAction.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule W.isGKModule.1 W.isGKModule.2.1
  obtain ⟨s',hs'⟩ := IsSemisimpleModule.lifting_property q' (show Function.Surjective q' from hs) LinearMap.id
  let s := (Representation.IntertwiningMap.equivLinearMapAsModule Y.groupAction W.groupAction).symm s'
  exact ⟨s.toLinearMap,fun k y => LinearMap.congr_fun (s.isIntertwining' k) y,
    fun y => LinearMap.congr_fun hs' y⟩

private theorem head_injective (π : Y.Space →ₗ[ℂ] L.Space) (hπ : RealSegmentHeadMap (Y := Y) (L := L) π)
    (i : L.Space →ₗ[ℂ] A.Space) (hi : L.Intertwines A i)
    (hirr : IsIrreducibleGKModule L.groupAction L.lieAction)
    (hw : RealSegmentIsotypicWitness (L := L) (A := A) i)
    (p : W.Space →ₗ[ℂ] A.Space) (q : W.Space →ₗ[ℂ] Y.Space)
    (hp : W.Intertwines A p) (hq : W.Intertwines Y q) (hs : Function.Surjective q)
    (hker : LinearMap.ker p ≤ LinearMap.ker q) : Function.Injective π := by
  obtain ⟨hπ,hsπ,hmax⟩ := hπ
  obtain ⟨V,hV,mV,ρ,j,⟨v,hv⟩,hj,hall⟩ := hw
  obtain ⟨s,hsk,hsq⟩ := compactSection q hq hs
  obtain ⟨t,htk,htπ⟩ := compactSection π hπ hsπ
  let f := p.comp (s.comp (t.comp j))
  have hf : LinearMap.range f ≤ LinearMap.range i := by
    apply hall
    intro k x
    simp only [f,LinearMap.comp_apply,hj,htk,hsk,hp.1,MonoidHom.id_apply]
  let w := s (t (j v))
  have hw : π (q w) ≠ 0 := by simpa only [w,hsq,htπ] using hv
  obtain ⟨l,hl⟩ := hf (show p w ∈ LinearMap.range f from ⟨v,rfl⟩)
  let U := ((LinearMap.range i).comap p).map q
  have hu : U = ⊤ := by
    by_contra h
    apply hw
    apply LinearMap.mem_ker.mp
    refine hmax U ?_ ?_ h ⟨w,⟨l,hl⟩,rfl⟩
    · rintro k _ ⟨x,⟨a,ha⟩,rfl⟩
      exact ⟨W.groupAction k x,⟨L.groupAction k a,by rw [hi.1,ha,hp.1]⟩,hq.1 k x⟩
    · rintro X _ ⟨x,⟨a,ha⟩,rfl⟩
      exact ⟨W.lieAction X x,⟨L.lieAction X a,by rw [hi.2,ha,hp.2]⟩,hq.2 X x⟩
  let M := (((LinearMap.ker π).comap q).map p).comap i
  have hm : M = ⊥ := by
    refine (hirr.2 M ?_ ?_).resolve_right ?_
    · rintro k a ⟨x,hx,hxa⟩
      refine ⟨W.groupAction k x,?_,by rw [hp.1,hxa,hi.1]⟩
      change π (q x) = 0 at hx
      change π (q (W.groupAction k x)) = 0
      rw [hq.1,hπ.1,hx,map_zero]
    · rintro X a ⟨x,hx,hxa⟩
      refine ⟨W.lieAction X x,?_,by rw [hp.2,hxa,hi.2]⟩
      change π (q x) = 0 at hx
      change π (q (W.lieAction X x)) = 0
      rw [hq.2,hπ.2,hx,map_zero]
    · intro he
      obtain ⟨x,hx,hxl⟩ := (show l ∈ M by rw [he]; trivial)
      have hqeq : q x = q w := by
        rw [← sub_eq_zero,← map_sub]
        exact hker (by rw [LinearMap.mem_ker,map_sub,hxl,hl,sub_self])
      exact hw (hqeq ▸ (show π (q x) = 0 from hx))
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,⟨a,ha⟩,rfl⟩ := (show y ∈ U by rw [hu]; trivial)
  have h : a ∈ M := ⟨x,hy,ha.symm⟩
  rw [hm,Submodule.mem_bot] at h
  exact hker (LinearMap.mem_ker.mpr (ha.symm.trans (by rw [h,map_zero])))

/-- The irreducible quotient of a subquotient is already the whole subquotient
if it accounts for a full compact type in the retained summand. -/
def RealSegmentProjectedHeadStatement : Prop :=
  ∀ (n : ℕ) (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (A H Y L : ModuleRep.{0,0,0} (glReal n).harishChandraPair),
    RealSegmentCentralProjection χ A H → RealSegmentCharacterSubquotient χ H Y →
    IsIrreducibleGKModule L.groupAction L.lieAction →
    ∀ (i : L.Space →ₗ[ℂ] A.Space), L.Intertwines A i → RealSegmentIsotypicWitness (L := L) (A := A) i →
    ∀ (π : Y.Space →ₗ[ℂ] L.Space), RealSegmentHeadMap (Y := Y) (L := L) π → Function.Bijective π

theorem realSegmentProjectedHead : RealSegmentProjectedHeadStatement := by
  rintro n χ A H Y L ⟨z,a,b,hz,_,hb,_,hab,_⟩ ⟨_,hχ,W,r,q,hr,inj,hq,surj⟩ hirr i hi hw π hπ
  refine ⟨head_injective π hπ i hi hirr hw (b.comp r) q (hb.comp hr) hq surj ?_, hπ.2.1⟩
  intro w h
  change b (r w) = 0 at h
  have hzero : lift ℂ W.lieAction z.val w = 0 := by
    apply inj
    rw [lift_apply_map_of_intertwines W.lieAction H.lieAction r (fun X v => hr.2 X v),
      ← hab, LinearMap.comp_apply, h, map_zero, map_zero]
  have he := lift_apply_map_of_intertwines W.lieAction Y.lieAction q (fun X v => hq.2 X v) z.val w
  rw [hzero,map_zero,hχ z,hz,map_one,Module.End.one_apply] at he
  exact he.symm

/-- A multiplicity-one compact representation of the retained module provides the witness. -/
theorem realSegmentIsotypicWitness_of_one {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (glReal n).maximalCompact V) (i : L.Space →ₗ[ℂ] A.Space)
    (hi : L.Intertwines A i) (hinj : Function.Injective i)
    (j : V →ₗ[ℂ] L.Space) (hj : ∀ k v, j (ρ k v) = L.groupAction k (j v))
    (hne : ∃ v, j v ≠ 0) (hm : Module.finrank ℂ (ρ.IntertwiningMap A.groupAction) = 1) :
    RealSegmentIsotypicWitness (L := L) (A := A) i := by
  refine ⟨V,_,_,ρ,j,hne,hj,?_⟩
  intro f hf
  let g := (i.comp j).intertwiningMap_of_isIntertwiningMap ρ A.groupAction (fun k v => by
    rw [LinearMap.comp_apply,hj,hi.1]; rfl)
  have hg : g ≠ 0 := by
    obtain ⟨v,hv⟩ := hne
    intro h
    apply hv
    apply hinj
    rw [map_zero]
    exact DFunLike.congr_fun h v
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one hm hg
    (f.intertwiningMap_of_isIntertwiningMap ρ A.groupAction hf)
  rintro _ ⟨v,rfl⟩
  exact ⟨a • j v, (map_smul i a _).trans (DFunLike.congr_fun ha v)⟩

#check RealSegmentProjectedHeadStatement
end Langlands.NormalizedIntertwining.Archimedean
