import Langlands.Representation.CuspidalInduction.TransferOrbit

/-! One selection in the universe of cyclic models determines an assignment
on every carrier. The same selection is used on the two sides of every
isomorphism. No scalar extension or dimension bound is part of the input. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
universe k u v t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type v} [Group E] [TopologicalSpace E]
    {T : Type t} [TopologicalSpace T] [MulAction G T]
    {D : DepthGeometry G T} {pairs : Subgroup G → Subgroup G → Prop}
    {q : E →* G} {χ : q.ker →* κˣ}

theorem GenuineCuspidal.map {A : SmoothRep.{k,v,w} κ E} {B : SmoothRep.{k,v,z} κ E}
    (h : GenuineCuspidal pairs χ A) (f : A.representation.Equiv B.representation) :
    GenuineCuspidal pairs χ B := by
  refine ⟨map_irred f h.1,⟨h.2.1.1,?_⟩,h.2.2.map f⟩
  intro a b
  obtain ⟨x,rfl⟩ := f.toLinearEquiv.surjective b
  change B.representation a.val (f x) = (χ a : κ) • f x
  refine (f.toIntertwiningMap.isIntertwining _ _ a.val x).symm.trans ?_
  exact (congrArg f.toLinearEquiv (h.2.1.2 a x)).trans (map_smul f.toLinearEquiv _ _)

variable [IsTopologicalGroup E]
abbrev SmallChoice (D : DepthGeometry G T) (pairs : Subgroup G → Subgroup G → Prop)
    (χ : q.ker →* κˣ) :=
  NaturalChoice D χ (fun A : SmoothRep.{k,v,max v k} κ E => GenuineCuspidal pairs χ A)

variable (s : SmallChoice D pairs χ) (A : SmoothRep.{k,v,w} κ E)
    (h : GenuineCuspidal pairs χ A)

def selected : Set (T × Submodule κ A) :=
  let M := model A.isSmooth h.1
  transport M.iso.symm (s.choose M.obj (h.map M.iso))

theorem selected_spec :
    (∃! i : Splittings D q, Occurring D A.representation i) ∧
    ∀ i, Occurring D A.representation i → RealizesAt D χ A.representation i (selected s A h) := by
  let M := model A.isSmooth h.1
  have c : GenuineCuspidal pairs χ M.obj := h.map M.iso
  obtain ⟨⟨i,hi,un⟩,spec⟩ := s.choose_spec.1 M.obj c
  refine ⟨⟨i,transport_occurring D hi M.iso.symm,
    fun j hj => un j (transport_occurring D hj M.iso)⟩,?_⟩
  intro j hj
  exact (spec j (transport_occurring D hj M.iso)).transfer D M.obj.isSmooth c.1 M.iso.symm
    A.isSmooth h.2.1

theorem selected_natural (B : SmoothRep.{k,v,z} κ E) (l : GenuineCuspidal pairs χ B)
    (e : A.representation.Equiv B.representation) :
    transport e (selected s A h) = selected s B l := by
  let M := model A.isSmooth h.1
  let N := model B.isSmooth l.1
  have eq := s.choose_spec.2 M.obj N.obj (h.map M.iso) (l.map N.iso)
    ((M.iso.symm.trans e).trans N.iso)
  change transport e (transport M.iso.symm (s.choose M.obj (h.map M.iso))) =
    transport N.iso.symm (s.choose N.obj (l.map N.iso))
  rw [← eq,transport_model,transport_trans]

theorem selected_types [IsTopologicalGroup G] (ext : Extension q) :
    letI := MulAction.compHom T q
    OrbitTypes.{k,v,t,w,z} A.representation (selected s A h) := by
  obtain ⟨⟨i,hi,_⟩,spec⟩ := selected_spec s A h
  exact (spec i hi).types D ext A.isSmooth h.1 (selected_natural s A h A h)

end CuspidalInduction.Cover
