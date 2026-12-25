import Langlands.Endoscopy.CoTempered.StarCentralPresentation

/-! # The central splitting from the local intertwining input -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u g r i o t v k l a

/-- The packet input gives compatibility of the operators at a tempered key of
the given group, and at every key of smaller degree. -/
private theorem central_compatible {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V)) (h : L.PacketInput G)
    {K : Option (Quadratic V)} (z : Key K) (hr : z.G = G ∨ z.G.degree < G.degree)
    (ht : z.G.Tempered z.ψ) : (L.ops K).Compatible z := by
  obtain ⟨H,rfl,ψ⟩ := z
  rcases hr with he | hl
  · change H = G at he
    subst H
    exact (h.1 ψ ht).2.1
  · exact (h.2 H hl ψ).2.1

/-- A realization as direct summands is transported along an equivalence of
representations. -/
private theorem transport_split {H : LocalGroup.{g}}
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ H.X U} {σ : Representation ℂ H.X V}
    {J : Type o} [Fintype J] (f : J → H.Irr.{g,r})
    (Z : Summands π (fun j => (H.model (f j)).representation)) (e : π.Equiv σ) :
    Nonempty (Summands σ (fun j => (H.model (f j)).representation)) := by
  refine ⟨{
    inc := fun j => e.toIntertwiningMap.comp (Z.inc j)
    proj := fun j => (Z.proj j).comp e.symm.toIntertwiningMap
    retract := ?_
    orthogonal := ?_
    total := ?_ }⟩
  · intro j v
    change Z.proj j (e.symm (e (Z.inc j v))) = v
    rw [e.symm_apply_apply, Z.retract]
  · intro j k h v
    change Z.proj j (e.symm (e (Z.inc k v))) = 0
    rw [e.symm_apply_apply, Z.orthogonal j k h]
  · intro v
    change ∑ j, e (Z.inc j (Z.proj j (e.symm v))) = v
    rw [← map_sum, Z.total, e.apply_symm_apply]

/-- The central model exists at a tempered presentation in range. -/
theorem starCentralPresentation : StarCentralPresentationStatement.{u,g,r,i,o,t,v,k,l,a} := by
  intro V _ _ L G h K P M Λ S ρ x b z q j d hr hs ht hp hb hg hei
  obtain ⟨N,⟨Z⟩,_⟩ := central_compatible L G h z hr ht q
  refine ⟨⟨z,hs,ht,hp,⟨q.gl j,?_,hb⟩,hg,?_⟩⟩
  · rw [q.blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩))))
  intro I
  obtain ⟨e⟩ := hei I
  let c := ((L.table K).packet q.residual).toSupport d
  refine ⟨N.Summand c.val, inferInstance, fun s => N.matchOcc ⟨d,s⟩, ?_⟩
  have eq : (fun s : N.Summand c.val => ((L.table K).packet z).label (N.matchOcc ⟨d,s⟩)) =
      N.label c.val := funext fun s => N.preserves ⟨d,s⟩
  let splits (f : N.Summand c.val → ((L.table K).group z).Irr.{g,r}) : Prop :=
    Nonempty (Summands (I.ind c.val) (fun j => (((L.table K).group z).model (f j)).representation))
  exact (congrArg splits eq).mpr
      (transport_split (H := (L.table K).group z) (N.label c.val) (Z c) e)

end Langlands.Endoscopy.CoTempered
