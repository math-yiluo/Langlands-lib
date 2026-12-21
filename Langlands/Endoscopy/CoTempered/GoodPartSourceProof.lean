import Langlands.Endoscopy.CoTempered.GoodPartSource
import Langlands.Endoscopy.CoTempered.GoodPartAubertProof

/-! # Recovering the inducing occurrence from tempered branching -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet StandardModules HarmonicAnalysis
open scoped Classical

universe u v w i g r o l

theorem InducesClass.unique {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {G : LocalGroup.{g}}
    {x y : Key K} {A : ParabolicModel (B.group x).X (G.X × (B.group y).X)} {γ : G.Irr.{g,r}}
    {k : (B.packet y).Occ} {π σ : (B.group x).Irr.{g,r}}
    (h : InducesClass B x y A γ k π) (h' : InducesClass B x y A γ k σ) : π = σ := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  obtain ⟨hπ, eqπ⟩ := π.val.exists_eq.choose_spec
  obtain ⟨hσ, eqσ⟩ := σ.val.exists_eq.choose_spec
  apply Subtype.ext
  exact eqπ.symm.trans (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hπ hσ).mpr
    ⟨e.symm.trans e'⟩).trans eqσ)

set_option maxHeartbeats 800000 in
theorem goodPartSource : GoodPartSourceStatement.{u,v,w,i,g,r,o,l} := by
  intro W _ _ K B G R J x y A γ h E
  have nat (k : E.Y.swap.old.Occ) (j : E.X.swap.old.Occ) :
      ∃ n : ℕ, E.I (E.Y.swap.old.label k) (E.X.swap.old.label j) = n := by
    obtain ⟨π,hπ,_⟩ := E.commute k
    rw [hπ, Finsupp.single_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨f,g,hf,hg,hs⟩ := (goodPartAubert B R J E.X E.assigned).2 E.Y E.assigned'
    h E.temp E.f E.I E.gen E.branch nat
  have lift (k : E.Y.swap.old.Occ) : ∃ π, E.I (E.Y.swap.old.label k) = Finsupp.single π 1 ∧
      InducesClass B x y A γ (g k) (J.dual _ π) := by
    obtain ⟨π,hπ,he⟩ := E.commute k
    refine ⟨π,hπ,?_⟩
    unfold InducesClass
    rwa [hg]
  have iff (j : E.X.swap.old.Occ) (k : E.Y.swap.old.Occ) :
      InducesClass B x y A γ (g k) ((B.packet x).label (f j)) ↔
      E.I (E.Y.swap.old.label k) (E.X.swap.old.label j) ≠ 0 := by
    obtain ⟨π,hπ,he⟩ := lift k
    rw [hπ,hf,Finsupp.single_apply]
    by_cases eq : π = E.X.swap.old.label j
    · subst π
      simp [he]
    · simp [eq]
      exact fun he' => eq (J.injective _ (he.unique he'))
  constructor
  · intro k
    obtain ⟨k,rfl⟩ := g.surjective k
    obtain ⟨π,_,he⟩ := lift k
    exact ⟨_,he⟩
  intro j
  obtain ⟨j,rfl⟩ := f.surjective j
  obtain ⟨⟨k,hk,hu⟩,hp⟩ := hs j
  constructor
  · refine ⟨g k,(iff j k).2 hk,?_⟩
    intro i hi
    obtain ⟨i,rfl⟩ := g.surjective i
    exact congrArg g (hu i ((iff j i).1 hi))
  intro i hi
  obtain ⟨i,rfl⟩ := g.surjective i
  exact (hp i ((iff j i).1 hi)).2

end Langlands.Endoscopy.CoTempered
