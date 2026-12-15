import Langlands.Representation.RealReductive.VoganBiproduct

/-! # Additivity of derived coinduction -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
open ModuleCochainComplex

universe u v u' v' u'' v'' w w' t
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {ι : Type t} {i : P.RelativePairHom Q} {n : ℕ}

/-- Pointwise sum of two cochain comparison maps. -/
def ModuleCochainComplex.Comparison.plus {I J : ModuleCochainComplex.{u,v,w} P}
    (f g : Comparison I J) : Comparison I J where
  app k := f.app k + g.app k
  int k := (f.int k).add (g.int k)
  comm k := by rw [LinearMap.add_comp, f.comm, g.comm, LinearMap.comp_add]

namespace DerivedPresentation
variable {X Y : ModuleRep.{u,v,w} P} {H M : ModuleRep.{u',v',w'} Q}
  {D : DerivedPresentation i n X H} {E : DerivedPresentation i n Y M}

theorem Lifts.add {r r' : X.Space →ₗ[ℂ] Y.Space} {s s' : H.Space →ₗ[ℂ] M.Space}
    (h : D.Lifts E r s) (h' : D.Lifts E r' s') : D.Lifts E (r + r') (s + s') := by
  obtain ⟨f,g,hf,hg,hs⟩ := h
  obtain ⟨f',g',hf',hg',hs'⟩ := h'
  refine ⟨f.plus f',g.plus g',?_,fun k => ?_,fun x => ?_⟩
  · simp only [Comparison.plus,LinearMap.add_comp,hf,hf',LinearMap.comp_add]
  · simp only [Comparison.plus,LinearMap.comp_add,hg,hg',LinearMap.add_comp]
  · rw [LinearMap.add_apply,hs,hs',← map_add]
    rfl

theorem lifts_zero (D : DerivedPresentation i n X H) (E : DerivedPresentation i n Y M) :
    D.Lifts E 0 0 := by
  refine ⟨⟨fun _ => 0,fun _ => ModuleRep.intertwines_zero _ _,fun _ => by simp⟩,
    ⟨fun _ => 0,fun _ => ModuleRep.intertwines_zero _ _,fun _ => by simp⟩,
    ?_,fun k => ?_,fun x => ?_⟩
  · simp
  · simp
  · exact (map_zero E.p).symm

theorem Lifts.sum {r : ι → X.Space →ₗ[ℂ] Y.Space} {s : ι → H.Space →ₗ[ℂ] M.Space}
    (h : ∀ a, D.Lifts E (r a) (s a)) (S : Finset ι) : D.Lifts E (∑ a ∈ S, r a) (∑ a ∈ S, s a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D.lifts_zero E
  | @insert a S ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha]; exact (h a).add ih

end DerivedPresentation

namespace ModuleRep.Biproduct
variable [Fintype ι] {X : ModuleRep.{u,v,w} P} {Y : ι → ModuleRep.{u,v,w} P}
  {H : ModuleRep.{u',v',w'} Q} {M : ι → ModuleRep.{u',v',w'} Q}

/-- A finite biproduct passes to any choices of derived values in the same degree. -/
theorem derived (B : Biproduct X Y) (h : IsDerivedRightAdjointValue i n X H)
    (hm : ∀ a, IsDerivedRightAdjointValue i n (Y a) (M a)) : Nonempty (Biproduct H M) := by
  obtain ⟨D⟩ := DerivedPresentation.nonempty h
  let E (a : ι) := Classical.choice (DerivedPresentation.nonempty (hm a))
  choose j hj ej using fun a => (E a).lifts D (B.hj a)
  choose p hp ep using fun a => D.lifts (E a) (B.hp a)
  have diag (a : ι) : (p a).comp (j a) = LinearMap.id := by
    have hd := (ep a).comp (ej a)
    rw [B.diag] at hd
    exact hd.unique (E a).lifts_id
  refine ⟨j,p,hj,hp,diag,fun a b hab => ?_,?_⟩
  · have ho := (ej a).comp (((ep a).comp (ej b)).comp (ep b))
    rw [B.off a b hab,LinearMap.zero_comp,LinearMap.comp_zero] at ho
    have hz := ho.unique (D.lifts_zero D)
    ext x
    have he := congrArg (p a) (DFunLike.congr_fun hz (j b x))
    have hd (k : ι) (y : (M k).Space) : p k (j k y) = y := DFunLike.congr_fun (diag k) y
    simpa only [LinearMap.comp_apply,hd,LinearMap.zero_apply,map_zero] using he
  · have ht := DerivedPresentation.Lifts.sum (fun a => (ej a).comp (ep a)) Finset.univ
    rw [B.total] at ht
    exact ht.unique D.lifts_id

variable {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {S : HarishChandraPair K'' L''}

theorem cohomological (B : Biproduct X Y) {f : P.RelativePairHom S} {g : S.RelativePairHom Q}
    (h : IsCohomologicallyInducedFromTwist f g n X H)
    (hm : ∀ a, IsCohomologicallyInducedFromTwist f g n (Y a) (M a)) :
    Nonempty (Biproduct H M) := by
  obtain ⟨C,c,hc,hC⟩ := h
  choose F d hd hF using hm
  obtain ⟨B'⟩ := B.rightAdjoint hc hd
  exact B'.derived hC hF

end ModuleRep.Biproduct
end Langlands.Archimedean.HarishChandraPair
