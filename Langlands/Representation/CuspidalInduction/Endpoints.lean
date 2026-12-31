import Langlands.Representation.CuspidalInduction.StepMap
import Langlands.Representation.CuspidalInduction.Subfactors
/-! A failed first-cell identity is witnessed by two pure irreducible
submodules, two incident old cells with nonzero product and a particular
endpoint intertwiner. The old projections need not commute across ends. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v w z
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K J : Subgroup G}
    {I : Type w} {L : Type z}

structure Endpoints (F : Layer π K I) (B : Layer π J L) (Y : Module.End κ V) where
  M : Subrepresentation (π.comp K.subtype)
  N : Subrepresentation (π.comp J.subtype)
  left : IsAtom M
  right : IsAtom N
  i : I
  j : L
  old_left : M.toSubmodule ≤ (F.R i).range
  old_right : N.toSubmodule ≤ (B.R j).range
  pure_left : M.toSubmodule ≤ (F.D i).space
  pure_right : N.toSubmodule ≤ (B.D j).space
  killed : M.toSubmodule ≤ Y.ker
  c : Module.End κ V
  equiv : CommutesWith (π.comp J.subtype) c
  into : ∀ x, c x ∈ N
  visible : ∃ x ∈ M, c x ≠ 0

namespace Endpoints
variable {F : Layer π K I} {B : Layer π J L} {Y : Module.End κ V}
    (e : Endpoints F B Y)

theorem old_product : ∃ v, B.R e.j (F.R e.i v) ≠ 0 := by
  obtain ⟨v,hv,nz⟩ := e.visible
  refine ⟨v,?_⟩
  rw [(F.central e.i).fixes (e.old_left hv)]
  intro h
  have keep := (B.central e.j).fixes (e.old_right (e.into v))
  rw [(B.central e.j).commutes e.c e.equiv,h,map_zero] at keep
  exact nz keep.symm

end Endpoints

namespace Layer
variable [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [CompactSpace J] [T2Space J] [TotallyDisconnectedSpace J]
    (F : Layer π K I) (B : Layer π J L) (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (smooth : IsSmooth π)

theorem choose_term (M : Subrepresentation (π.comp K.subtype)) (h : IsAtom M)
    (sub : M.toSubmodule ≤ (F.proj hK smooth).range) :
    ∃ i, M.toSubmodule ≤ (F.R i).range ∧ M.toSubmodule ≤ (F.D i).space := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  rw [F.range,space,Full.member F.full_term h] at sub
  obtain ⟨i,hi⟩ := sub
  rw [F.term_eq,le_inf_iff] at hi
  exact ⟨i,hi⟩

theorem failure {Y : Module.End κ V} (equiv : CommutesWith (π.comp K.subtype) Y)
    (nest : ∀ v, F.proj hK smooth (Y v) = Y v ∧ Y (F.proj hK smooth v) = Y v)
    (idem : ∀ v, Y (Y v) = Y v) {v : V}
    (ne : B.proj hJ smooth (F.proj hK smooth v) ≠ B.proj hJ smooth (Y v)) :
    Nonempty (Endpoints F B Y) := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  let _ : IsSemisimpleModule (MonoidAlgebra κ J) (_root_.Representation.asModule (π.comp J.subtype)) :=
    SmoothMaschke.isSemisimpleModule hJ _ (Factors.restricted J smooth).isSmooth
  let S : Subrepresentation (π.comp K.subtype) :=
    { toSubmodule := (F.proj hK smooth).range ⊓ Y.ker
      apply_mem_toSubmodule := by
        intro g x hx
        refine ⟨(F.isCentral hK smooth).full.stable g _ hx.1,?_⟩
        change Y ((π.comp K.subtype) g x) = 0
        rw [equiv g,show Y x = 0 from hx.2,map_zero] }
  have fail : ¬ S.toSubmodule ≤ (B.proj hJ smooth).ker := by
    intro le
    have mem : F.proj hK smooth v - Y v ∈ S := by
      refine ⟨⟨v - Y v,by rw [map_sub,(nest v).1]⟩,?_⟩
      change Y (F.proj hK smooth v - Y v) = 0
      rw [map_sub,(nest v).2,idem,sub_self]
    have eq := LinearMap.mem_ker.mp (le mem)
    rw [map_sub,sub_eq_zero] at eq
    exact ne eq
  obtain ⟨M,hm,sub,x,hx,hn⟩ := atom_witness S _ fail
  have nz : B.proj hJ smooth x ≠ 0 := fun e => hn (LinearMap.mem_ker.mpr e)
  obtain ⟨N,hN,le,f,hf,into,see⟩ := atom_projection (B.isCentral hJ smooth).sub
    (show B.proj hJ smooth x ∈ (B.proj hJ smooth).range from ⟨x,rfl⟩) nz
  obtain ⟨i,hi,hpi⟩ := F.choose_term hK smooth M hm (fun _ hw => (sub hw).1)
  obtain ⟨j,hj,hpj⟩ := B.choose_term hJ smooth N hN le
  refine ⟨⟨M,N,hm,hN,i,j,hi,hj,hpi,hpj,fun _ hw => (sub hw).2,f.comp (B.proj hJ smooth),
    ?_,fun _ => into _,x,hx,see⟩⟩
  intro g w
  rw [LinearMap.comp_apply,(B.isCentral hJ smooth).equivariant g,hf g,LinearMap.comp_apply]

end Layer
end CuspidalInduction
