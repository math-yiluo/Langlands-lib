import Langlands.Representation.CuspidalInduction.Reindex
import Langlands.Representation.CuspidalInduction.CoverChoice

/-! The iteration need only be constructed in the carrier universe of the
parahoric functors. Transport uses the same field throughout. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Parahoric.Coefficients
universe k u v w t z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type v} [Group E] [TopologicalSpace E]
    {T : Type t} [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) (pairs : Subgroup G → Subgroup G → Prop)
    {q : E →* G} (χ : q.ker →* κˣ) (seg : T → T → Set T)

def AtStart (i : Splittings D q) (A : SmoothRep.{k,v,w} κ E) : Prop :=
  GenuineCuspidal pairs χ A ∧ Occurring D A.representation i

theorem AtStart.map {i : Splittings D q} {A : SmoothRep.{k,v,w} κ E}
    {B : SmoothRep.{k,v,z} κ E} (h : AtStart D pairs χ i A)
    (f : A.representation.Equiv B.representation) : AtStart D pairs χ i B := by
  refine ⟨⟨map_irred f h.1.1,⟨h.1.2.1.1,?_⟩,h.1.2.2.map f⟩,transport_occurring D h.2 f⟩
  intro a b
  obtain ⟨x,rfl⟩ := f.toLinearEquiv.surjective b
  change B.representation a.val (f x) = (χ a : κ) • f x
  refine (f.toIntertwiningMap.isIntertwining _ _ a.val x).symm.trans ?_
  exact (congrArg f.toLinearEquiv (h.1.2.1.2 a x)).trans (map_smul f.toLinearEquiv _ _)

def Chains : Prop :=
  letI := MulAction.compHom T q
  ∃ R : ∀ (i : Splittings D q) (A : SmoothRep.{k,v,w} κ E),
      AtStart D pairs χ i A → Refinements A seg (level D i.2),
    ∀ i (A B : SmoothRep.{k,v,w} κ E) h l (a : A.representation.Equiv B.representation) n x v,
      a.toLinearEquiv ((R i A h).P n x v) = (R i B l).P n x (a.toLinearEquiv v)

theorem chains_of_models (small : Chains.{k,u,v,max v k,t} D pairs χ seg) :
    Chains.{k,u,v,w,t} D pairs χ seg := by
  let _ := MulAction.compHom T q
  obtain ⟨R,nat⟩ := small
  let M (i : Splittings D q) (A : SmoothRep.{k,v,w} κ E) (h : AtStart D pairs χ i A) :=
    model A.isSmooth h.1.1
  have lift (i : Splittings D q) (A : SmoothRep.{k,v,w} κ E) (h : AtStart D pairs χ i A) :
      AtStart D pairs χ i (M i A h).obj := AtStart.map D pairs χ h (M i A h).iso
  refine ⟨fun i A h => (R i _ (lift i A h)).reindex (M i A h).iso,?_⟩
  intro i A B h l a
  exact pull_natural (M i A h) (M i B l) (R i _ (lift i A h)) (R i _ (lift i B l))
    (nat i _ _ _ _) a

end CuspidalInduction.Cover
