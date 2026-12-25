import Langlands.Endoscopy.Classification.LateStages
import Langlands.Endoscopy.Classification.InducedUnitarityProof
import Langlands.Endoscopy.Classification.LateComparisonProof

/-! # Unitarity after all local character relations -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Index Langlands.Weil.Local

universe u v w i g r o a e j z b
variable {W : Type u} [Group W] [TopologicalSpace W]

theorem Index.degree_pos_of_not_tempered {G : Index (Quadratic W)} {ψ : G.Param}
    (h : ¬ G.Tempered ψ) : 0 < G.degree := by
  by_contra! he
  have hz := Nat.eq_zero_of_le_zero he
  have : IsEmpty (Fin G.degree) := by rw [hz]; infer_instance
  obtain ⟨ρ, hr, -⟩ := ψ.property
  exact h ⟨ρ, hr, fun _ => Subsingleton.elim _ _⟩

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {C : Comparisons W}
    {G : Index (Quadratic W)}

theorem unitary_of_positiveInduction (below : (L.claims C).Below G) (ψ : G.Param)
    (h : (L.table G.extension).PositiveInduction (L.ops G.extension).linear (G.key ψ)) :
    (L.table G.extension).UnitaryMembers (G.key ψ) := by
  let B := L.table G.extension
  let T := (L.ops G.extension).linear
  obtain ⟨p, P, hn, hg, d, m, hm, -⟩ := h
  have hy := L.unitaryMembers_below below p.residual p.smaller
  have hu : ∀ c, IsUnitarizable (p.ind T P c) :=
    T.inductionPreservesForms (G.key ψ) p.residual p.t p.gl P hn hg hy
  intro j
  obtain ⟨k, rfl⟩ := m.surjective j
  rw [hm]
  let c := (B.packet p.residual).toSupport k.1
  exact (hu c).of_injective ((d.splitting c).inc k.2)
    (Function.LeftInverse.injective (g := (d.splitting c).proj k.2) ((d.splitting c).retract k.2))

theorem lateInput_of_earlier (allG : (L.claims C).AllParameters G)
    (h : L.EarlierInput.{u,v,w,i,g,r,o,a,e,j,z,b} G) :
    L.LateInput.{u,v,w,i,g,r,o,a,e,j,z,b} G := by
  intro ψ hψ
  obtain ⟨F, hd, he⟩ := h ψ hψ
  exact ⟨F, hd, F.extract (allG ψ).1.2.2 he⟩

theorem unitary_of_lateInput (below : (L.claims C).Below G)
    (allG : (L.claims C).AllParameters G) (localForms : L.LocalForms C G)
    (h : L.LateInput.{u,v,w,i,g,r,o,a,e,j,z,b} G) : (L.claims C).UnitaryStage G := by
  intro ψ
  by_cases ht : G.Tempered ψ
  · have hr := localForms.early.restricted G rfl below
    have hu := (localForms.early.tempered G rfl below hr ψ ht).2.2
    exact fun j => localForms.tempered ψ _ (hu j)
  have hpos := degree_pos_of_not_tempered ht
  by_cases hd : (L.table G.extension).DistinctGood (G.key ψ)
  · obtain ⟨F, hF, he⟩ := h ψ ⟨hpos, ht, hd⟩
    exact F.unitary_members hpos he hF
  exact L.unitary_of_positiveInduction below ψ (localForms.induced below allG ψ ht hd)

theorem lateSteps_of_sources (C : Comparisons W) (N : ℕ)
    (h : L.LateSources.{u,v,w,i,g,r,o,a,e,j,z,b}
      (L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C) N)
    (G : Index (Quadratic W)) (hG : G.degree = N) :
    L.LateSteps (L.lateComparisons.{u,v,w,i,g,r,o,a,e,j,z,b} C) G := by
  constructor
  · intro below allG
    exact L.lateInput_of_earlier allG (h.earlier G hG below allG)
  · intro below allG hlate
    exact L.unitary_of_lateInput below allG (h.forms G hG) hlate

end LocalSystem

theorem lateStages : LateStagesStatement.{u,v,w,i,g,r,o,a,e,j,z,b} := by
  refine ⟨?_, ?_⟩
  · intro W _ _ L C N D h G hG
    exact L.lateSteps_of_sources C N h G hG
  intro p _ F W L C D A sources
  have steps : ∀ G, L.LateSteps D G := fun G => L.lateSteps_of_sources C _ (sources _) G rfl
  refine ⟨steps, mixedPlane_not_tempered W, mixedPlane_not_coTempered W, ?_⟩
  intro below allG
  have hs := steps (oddSO 2)
  exact hs.2 below allG (hs.1 below allG) (mixedPlane W)

end Langlands.Endoscopy.Classification
