import Langlands.Representation.CuspidalInduction.OrbitTypes
import Langlands.Representation.CuspidalInduction.CoverChains

/-! Transport of an inducing orbit between arbitrary carrier universes.
The transferred coordinates give bijectivity for the new inclusion itself. -/
noncomputable section
namespace CuspidalInduction
open Langlands
universe k u v t w z l
variable {κ : Type k} [Field κ] {E : Type v} [Group E] {T : Type t}
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ E V}
    {W : Type z} [AddCommGroup W] [Module κ W] {σ : Representation κ E W}
    {Y : Type l} [AddCommGroup Y] [Module κ Y] {τ : Representation κ E Y}

theorem transport_trans (e : π.Equiv σ) (f : σ.Equiv τ) (O : Set (T × Submodule κ V)) :
    transport f (transport e O) = transport (e.trans f) O := by
  unfold transport
  rw [Set.image_image]
  apply congrArg (fun g => g '' O)
  funext x
  refine Prod.ext rfl ?_
  apply SetLike.ext
  intro w
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,⟨v,hv,rfl⟩,rfl⟩

theorem transport_model (e : π.Equiv σ) (f : σ.Equiv τ) (O : Set (T × Submodule κ V)) :
    transport f.symm (transport (e.trans f) O) = transport e O := by
  rw [transport_trans]
  have eq : (e.trans f).trans f.symm = e := by
    ext x
    exact f.symm_apply_apply (e x)
  rw [eq]

theorem SeparatedFamily.pushforward [MulAction E T] {P : T → Module.End κ V}
    (s : SeparatedFamily π P) (e : π.Equiv σ) :
    ∃ Q : T → Module.End κ W, SeparatedFamily σ Q ∧ transport e (locus P) = locus Q := by
  let Q (x : T) := e.toLinearEquiv.toLinearMap.comp
    ((P x).comp e.toLinearEquiv.symm.toLinearMap)
  have act (x : T) (v : V) : e.toLinearEquiv (P x v) = Q x (e.toLinearEquiv v) := by
    simp only [Q,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨Q,?_,transport_locus e act⟩
  have intertwine (g : E) (v : V) : e.toLinearEquiv (π g v) = σ g (e.toLinearEquiv v) :=
    e.toIntertwiningMap.isIntertwining _ _ g v
  constructor
  · intro g x w
    obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective w
    rw [← intertwine,← act,← act,← intertwine,s.equivariant]
  · intro x w
    obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective w
    rw [← act,← act,s.idempotent]
  intro x y ne w
  obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective w
  rw [← act,← act,s.orthogonal _ _ ne,map_zero]

namespace Cover
variable {G : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) {q : E →* G} {χ : q.ker →* κˣ}
    {i : Splittings D q} {O : Set (T × Submodule κ V)}

theorem RealizesAt.transfer (h : RealizesAt D χ π i O) (sm : IsSmooth π)
    (hi : π.IsIrreducible) (e : π.Equiv σ) (sm' : IsSmooth σ) (gen : Genuine χ σ) :
    RealizesAt D χ σ i (transport e O) := by
  let _ := MulAction.compHom T q
  obtain ⟨x,hH,op,A,nz,fix,fin,_,_,ker,bij,_,orbit⟩ := h
  obtain ⟨P,s,eq⟩ := coordinates sm hi nz bij
  obtain ⟨Q,b,eq'⟩ := s.pushforward e
  rw [orbit,← eq,eq']
  have hx : (x,A.toSubmodule) ∈ locus P := by
    rw [eq]
    exact ⟨1,one_smul _ _,by rw [map_one]; exact Submodule.map_id _⟩
  have hy : (x,A.toSubmodule.map e.toLinearEquiv.toLinearMap) ∈ locus Q := by
    rw [← eq']
    exact ⟨_,hx,rfl⟩
  have ran : A.toSubmodule.map e.toLinearEquiv.toLinearMap = (b.fiber x).toSubmodule := hy.2
  have ne : (b.fiber x).toSubmodule ≠ ⊥ := mt LinearMap.range_eq_bot.mp hy.1
  have irr := map_irred e hi
  refine ⟨x,hH,op,b.fiber x,ne,?_,?_,smooth_subspace sm' _,
    irreducible_of_separation sm' irr op _ ne (b.separates x),?_,
    b.fiber_bijective irr hy.1 sm' op,b.printed_bijective irr hy.1 sm' op,
    b.locus_eq sm' irr x hy.1 op⟩
  · rw [← ran]
    rintro _ ⟨v,hv,rfl⟩
    exact map_fixed e (fix hv)
  · rw [← ran]
    let f := e.toLinearEquiv.toLinearMap.comp A.toSubmodule.subtype
    rw [show A.toSubmodule.map e.toLinearEquiv.toLinearMap = f.range by
      dsimp only [f]; rw [LinearMap.range_comp,Submodule.range_subtype]]
    infer_instance
  intro a
  obtain ⟨ha,_⟩ := ker a
  exact ⟨ha,fun w => Subtype.ext (gen.2 a w.val)⟩

end Cover
end CuspidalInduction
