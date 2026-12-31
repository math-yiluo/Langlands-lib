import Langlands.Representation.CuspidalInduction.Coordinates

/-! Section 12.2 and the full stabilizer assertion of 12.3 for every
member of the chosen orbit. The inducing and test spaces may be in
different universes. The inverse of extension is actual restriction. -/
noncomputable section
namespace CuspidalInduction
open Langlands MulAction
open scoped NNReal Classical
universe k u t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {T : Type t} [MulAction G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {O : Set (T × Submodule κ V)}

def OrbitTypes (π : Representation κ G V) (O : Set (T × Submodule κ V)) : Prop :=
  ∃ (P : T → Module.End κ V) (s : SeparatedFamily π P), locus P = O ∧
    DirectSum.IsInternal (fun y : {y // P y ≠ 0} => (s.fiber y.val).toSubmodule) ∧
    ∀ (x : T) (U : Submodule κ V), (x,U) ∈ O →
      let H := stabilizer G x
      let W := s.fiber x
      W.toSubmodule = U ∧ FiniteDimensional κ U ∧
      IsSmooth W.toRepresentation ∧ W.toRepresentation.IsIrreducible ∧
      (∀ g : G, ∀ (y : T) (Y : Submodule κ V), (y,Y) ∈ O → (U.map (π g) = Y ↔ g • x = y)) ∧
      (∃ ho : IsOpen (H : Set G), Function.Bijective (inducedInclusion π H ho W)) ∧
      Function.Bijective (LeftModel.sum H W) ∧
      (∀ {Y : Type z} [AddCommGroup Y] [Module κ Y] (σ : Representation κ G Y), σ.IsIrreducible →
        ((∃ f : W.toRepresentation.IntertwiningMap (σ.comp H.subtype), f ≠ 0) ↔
          Nonempty (π.Equiv σ))) ∧
      ∃ e : (W.toRepresentation.IntertwiningMap W.toRepresentation) ≃ₐ[κ]
          (π.IntertwiningMap π),
        (∀ f g (w : W.toSubmodule), e f (π g w.val) = π g (f w).val) ∧
        ∀ f (w : W.toSubmodule), (e.symm f w).val = f w.val

theorem orbit_types (sm : IsSmooth π) (irr : π.IsIrreducible)
    (op : ∀ x : T, IsOpen (stabilizer G x : Set G)) {x : T}
    {W : Subrepresentation (π.comp (stabilizer G x).subtype)} (nz : W.toSubmodule ≠ ⊥)
    (fin : FiniteDimensional κ W.toSubmodule)
    {ho : IsOpen (stabilizer G x : Set G)}
    (bij : Function.Bijective (inducedInclusion π _ ho W)) (orb : O = orbitOf π x W.toSubmodule)
    (nat : ∀ a : π.Equiv π, transport a O = O) : OrbitTypes.{k,u,t,w,z} π O := by
  classical
  obtain ⟨P,s,e⟩ := coordinates sm irr nz bij
  have eq := e.trans orb.symm
  rw [← eq] at nat ⊢
  have hx : (x,W.toSubmodule) ∈ locus P := by
    rw [e]
    exact ⟨1,one_smul _ _,by rw [map_one]; exact Submodule.map_id _⟩
  refine ⟨P,s,rfl,s.direct_sum irr hx.1,?_⟩
  intro y U hy
  have hy' : U = (P y).range := hy.2
  have dim : FiniteDimensional κ U := by
    rw [e] at hy
    obtain ⟨g,_,u⟩ := hy
    change W.toSubmodule.map (π g) = U at u
    rw [← u]
    let f := (π g).comp W.toSubmodule.subtype
    rw [show W.toSubmodule.map (π g) = f.range by
      rw [show f = (π g).comp W.toSubmodule.subtype from rfl,LinearMap.range_comp,
        Submodule.range_subtype]]
    infer_instance
  have n : P y ≠ 0 := hy.1
  refine ⟨hy'.symm,dim,smooth_subspace sm _,
    irreducible_of_separation sm irr (op y) (s.fiber y) (mt LinearMap.range_eq_bot.mp n)
      (s.separates y),?_,⟨op y,s.fiber_bijective irr n sm (op y)⟩,
    s.printed_bijective irr n sm (op y),?_,s.endomorphisms irr n nat sm (op y)⟩
  · intro g t Y ht
    rw [hy',show Y = (P t).range from ht.2]
    exact s.transporter n g
  intro Y _ _ σ hs
  exact s.detects irr n sm (op y) σ hs

theorem Realizes.types [TopologicalSpace T] (D : DepthGeometry G T)
    (h : Realizes π D.K O) (sm : IsSmooth π) (irr : π.IsIrreducible)
    (nat : ∀ a : π.Equiv π, transport a O = O) : OrbitTypes.{k,u,t,w,z} π O := by
  obtain ⟨_,x,ho,W,nz,_,fin,_,_,bij,orb⟩ := h
  exact orbit_types sm irr D.openStab nz fin bij orb nat

namespace Cover
universe v
variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [TopologicalSpace T] (D : DepthGeometry G T)
    {q : E →* G} {χ : q.ker →* κˣ} {ρ : Representation κ E V}

theorem RealizesAt.types (ext : Extension q) {i : Splittings D q}
    (h : RealizesAt D χ ρ i O) (sm : IsSmooth ρ) (irr : ρ.IsIrreducible)
    (nat : ∀ a : ρ.Equiv ρ, transport a O = O) :
    letI := MulAction.compHom T q
    OrbitTypes.{k,v,t,w,z} ρ O := by
  let _ := MulAction.compHom T q
  obtain ⟨x,_,ho,W,nz,_,fin,_,_,_,bij,_,orb⟩ := h
  exact orbit_types sm irr (open_stabilizer D ext) nz fin bij orb nat

end Cover
end CuspidalInduction
