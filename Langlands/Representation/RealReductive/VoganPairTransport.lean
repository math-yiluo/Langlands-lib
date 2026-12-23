import Langlands.Representation.RealReductive.VoganMixedInduction

/-! # Reparametrizing the source of derived coinduction -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
universe u v u' v' u'' v'' w z
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {M : Type v'} [LieRing M] [LieAlgebra ℂ M] {Q : HarishChandraPair K' M}
  {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {N : Type v''} [LieRing N] [LieAlgebra ℂ N] {A : HarishChandraPair K'' N}

/-- A geometric isomorphism of two sources over the same target pair. -/
structure PairTransport (i : P.RelativePairHom A) (j : Q.RelativePairHom A) where
  forward : P.RelativePairHom Q
  backward : Q.RelativePairHom P
  geom : forward.IsGeometric
  invGeom : backward.IsGeometric
  group_left : Function.LeftInverse backward.groupHom forward.groupHom
  group_right : Function.RightInverse backward.groupHom forward.groupHom
  lie_left : Function.LeftInverse backward.lieHom forward.lieHom
  lie_right : Function.RightInverse backward.lieHom forward.lieHom
  group_over : ∀ k, j.groupHom (forward.groupHom k) = i.groupHom k
  lie_over : ∀ x, j.lieHom (forward.lieHom x) = i.lieHom x

namespace PairTransport
variable {i : P.RelativePairHom A} {j : Q.RelativePairHom A} (D : PairTransport i j)

def symm : PairTransport j i where
  forward := D.backward
  backward := D.forward
  geom := D.invGeom
  invGeom := D.geom
  group_left := D.group_right
  group_right := D.group_left
  lie_left := D.lie_right
  lie_right := D.lie_left
  group_over k := by rw [← D.group_over, D.group_right]
  lie_over x := by rw [← D.lie_over, D.lie_right]

omit [TopologicalSpace K''] in
/-- Extension across a monomorphism can be performed in the original pair. -/
theorem injective {I : ModuleRep.{u',v',w} Q} (h : I.IsInjective) :
    (I.restrictAlong D.forward D.geom).IsInjective := by
  intro X Y f g hf hfi hg
  obtain ⟨a,ha,he⟩ := h (X.restrictAlong D.backward D.invGeom)
    (Y.restrictAlong D.backward D.invGeom) f g
    ⟨fun k => hf.1 (D.backward.groupHom k),fun x => hf.2 (D.backward.lieHom x)⟩ hfi
    ⟨fun k t => by
      change g (X.groupAction (D.backward.groupHom k) t) = I.groupAction k (g t)
      have e : g (X.groupAction (D.backward.groupHom k) t) =
          I.groupAction (D.forward.groupHom (D.backward.groupHom k)) (g t) :=
        hg.1 (D.backward.groupHom k) t
      rwa [D.group_right] at e,
     fun x t => by
      change g (X.lieAction (D.backward.lieHom x) t) = I.lieAction x (g t)
      have e : g (X.lieAction (D.backward.lieHom x) t) =
          I.lieAction (D.forward.lieHom (D.backward.lieHom x)) (g t) :=
        hg.2 (D.backward.lieHom x) t
      rwa [D.lie_right] at e⟩
  refine ⟨a,⟨?_,?_⟩,he⟩
  · intro k t
    have e : a (Y.groupAction (D.backward.groupHom (D.forward.groupHom k)) t) =
        I.groupAction (D.forward.groupHom k) (a t) := ha.1 (D.forward.groupHom k) t
    rwa [D.group_left] at e
  · intro x t
    have e : a (Y.lieAction (D.backward.lieHom (D.forward.lieHom x)) t) =
        I.lieAction (D.forward.lieHom x) (a t) := ha.2 (D.forward.lieHom x) t
    rwa [D.lie_left] at e

theorem adjoint {X : ModuleRep.{u',v',w} Q} {V : ModuleRep.{u'',v'',w} A}
    {c : V.Space →ₗ[ℂ] X.Space} (h : ModuleRep.IsRightAdjointValue j X V c) :
    ModuleRep.IsRightAdjointValue i (X.restrictAlong D.forward D.geom) V c := by
  obtain ⟨hj,hg,hl,hu⟩ := h
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · exact (hj.1.comp D.geom.1).congr (fun k => D.group_over k)
  · intro γ x hx
    have e := hj.2 _ _ (D.geom.2 γ x hx)
    simp only [D.group_over,D.lie_over] at e
    exact e
  · intro k t
    rw [← D.group_over]
    exact hg _ _
  · intro x t
    rw [← D.lie_over]
    exact hl _ _
  · intro T f hf hf'
    apply hu T f
    · intro k t
      rw [← D.symm.group_over]
      have e : f (T.groupAction (i.groupHom (D.backward.groupHom k)) t) =
          X.groupAction (D.forward.groupHom (D.backward.groupHom k)) (f t) :=
        hf (D.backward.groupHom k) t
      rwa [D.group_right] at e
    · intro x t
      rw [← D.symm.lie_over]
      have e : f (T.lieAction (i.lieHom (D.backward.lieHom x)) t) =
          X.lieAction (D.forward.lieHom (D.backward.lieHom x)) (f t) :=
        hf' (D.backward.lieHom x) t
      rwa [D.lie_right] at e

/-- Reuse the target complex and its cohomology in every degree. -/
theorem derived {X : ModuleRep.{u',v',w} Q} {Y : ModuleRep.{u,v,w} P} {n : ℕ}
    {H : ModuleRep.{u'',v'',z} A} (h : IsDerivedRightAdjointValue j n X H)
    (e : Y.IsEquivalentAlong X D.forward.groupHom D.forward.lieHom) :
    IsDerivedRightAdjointValue i n Y H := by
  obtain ⟨I,J,⟨hi,f,hf,hj,hr,he⟩,⟨c,hc,hd⟩,ha⟩ := h
  have h' : IsDerivedRightAdjointValue i n (X.restrictAlong D.forward D.geom) H :=
    ⟨I.restrictAlong D.forward D.geom,J,
      ⟨fun n => D.injective (hi n),f,⟨fun k => hf.1 (D.forward.groupHom k),
        fun x => hf.2 (D.forward.lieHom x)⟩,hj,hr,he⟩,⟨c,fun n => D.adjoint (hc n),hd⟩,ha⟩
  exact h'.change_input e

end PairTransport
end Langlands.Archimedean.HarishChandraPair
