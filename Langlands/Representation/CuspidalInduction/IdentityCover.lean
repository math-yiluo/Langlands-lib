import Langlands.Representation.CuspidalInduction.CoverChoice
import Langlands.Representation.CuspidalInduction.CoverCuspidal

/-! Ordinary compact induction as the specialization to the identity
cover. Subgroups, vectors, maps and the selected orbit stay unchanged. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
universe k u w t
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type t} [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    {V : Type w} [AddCommGroup V] [Module κ V] (π : Representation κ G V)

theorem identity_extension : Extension (MonoidHom.id G) where
  onto := Function.surjective_id
  cont := continuous_id
  opened := IsOpenMap.id
  finite := (Set.finite_singleton (1 : G)).subset (fun _ h => h)
  central := fun z hz => by
    change z = 1 at hz
    rw [hz]
    exact Subgroup.one_mem _

theorem identity_genuine : Genuine (1 : (MonoidHom.id G).ker →* κˣ) π :=
  ⟨fun a b _ => Subtype.ext ((show a.val = 1 from a.property).trans
      (show b.val = 1 from b.property).symm),
    fun z v => by
      change π z.val v = (1 : κ) • v
      rw [show z.val = 1 from z.property,map_one,Module.End.one_apply,one_smul]⟩

def identity_section {X : Type*} (K : X → Subgroup G) : SectionAt (MonoidHom.id G) K where
  lift x := (K x).subtype
  cont _ := continuous_subtype_val
  proj _ _ := rfl
  equiv _ _ _ _ _ h := h

omit [TopologicalSpace G] in
theorem identity_range {H : Subgroup G} {s : H →* G} (proj : ∀ a, (MonoidHom.id G) (s a) = a.val) :
    s.range = H := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    exact (show s a = a.val from proj a).symm ▸ a.property
  intro hg
  exact ⟨⟨_,hg⟩,proj _⟩

theorem identity_radicals (pairs : Subgroup G → Subgroup G → Prop)
    (norm : ∀ P U, pairs P U → ∀ g ∈ P, ∀ u ∈ U, g*u*g⁻¹ ∈ U) :
    canonicalRadicals pairs (MonoidHom.id G) = radicals pairs := by
  ext H
  constructor
  · rintro ⟨P,U,h,t,ht,rfl⟩
    rw [identity_range ht.1.2]
    exact ⟨P,h⟩
  rintro ⟨P,h⟩
  exact ⟨P,H,h,H.subtype,⟨⟨continuous_subtype_val,fun _ => rfl⟩,
    fun g hg u => ⟨⟨_,norm _ _ h g hg u.val u.property⟩,rfl,rfl⟩⟩,
    identity_range (fun _ => rfl)⟩

theorem identity_levels : splittingLevels D (MonoidHom.id G) π = depths π D.K := by
  ext r
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨x,hx⟩ := Appears.occurs.mp hj
    rw [identity_range (j.proj x)] at hx
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact ⟨identity_section _,x,hx.choose,hx.choose_spec.1,hx.choose_spec.2⟩

variable [IsTopologicalGroup G]

theorem ordinary_orbit {i : Splittings D (MonoidHom.id G)} (a : Occurring D π i)
    {O : Set (T × Submodule κ V)} (h : RealizesAt D (1 : (MonoidHom.id G).ker →* κˣ) π i O) :
    Realizes π D.K O := by
  have m := a.1
  rw [identity_levels] at m
  have eq : depth π D.K = i.1 := m.csInf_eq
  obtain ⟨x,_,ho,W,n,fix,fin,sm,hi,_,bij,_,orb⟩ := h
  rw [identity_range (i.2.proj x)] at fix
  rw [Realizes,eq]
  exact ⟨m,x,ho,W,n,fix,fin,sm,hi,bij,orb⟩

theorem ordinary_choice (pairs : Subgroup G → Subgroup G → Prop)
    (norm : ∀ P U, pairs P U → ∀ g ∈ P, ∀ u ∈ U, g*u*g⁻¹ ∈ U)
    (h : NaturalChoice D (1 : (MonoidHom.id G).ker →* κˣ)
      (fun A : SmoothRep.{k,u,w} κ G => GenuineCuspidal pairs 1 (q := (MonoidHom.id G)) A)) :
    CuspidalInduction.NaturalChoice D.K (fun A : SmoothRep.{k,u,w} κ G =>
      A.IsIrreducible ∧ Vanishes A.representation (radicals pairs)) := by
  obtain ⟨O,ok,nat⟩ := h
  have c (A : SmoothRep.{k,u,w} κ G)
      (hA : A.IsIrreducible ∧ Vanishes A.representation (radicals pairs)) :
      GenuineCuspidal pairs 1 (q := (MonoidHom.id G)) A := by
    refine ⟨hA.1,identity_genuine _,?_⟩
    rw [identity_radicals pairs norm]
    exact hA.2
  refine ⟨fun A hA => O A (c A hA),?_,fun _ _ _ _ e => nat _ _ _ _ e⟩
  intro A hA
  obtain ⟨⟨i,a,_⟩,spec⟩ := ok A (c A hA)
  exact ordinary_orbit D A.representation a (spec i a)

end CuspidalInduction.Cover
