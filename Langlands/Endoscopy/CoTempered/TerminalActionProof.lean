import Langlands.Endoscopy.CoTempered.TerminalAction

/-! # Transport of the terminal models on a packet splitting -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted TerminalAction

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The outside equation gives full endomorphisms and a total comparison, and
total comparisons at the inducing occurrences give the images of every splitting. -/
theorem terminalAction : TerminalActionStatement := by
  constructor
  · intro G _ _ V W _ _ _ _ ρ σ A T M hs F stable ho
    obtain ⟨H, D, L, χ, range, hχ, outside⟩ := ho
    have triv : ∀ h : H, χ h = 1 := by
      intro h
      rcases hχ with rfl | ⟨rfl, _⟩
      · rfl
      · exact D.character_of_mem h.property
    refine ⟨L.fullEndomorphisms_of_component D stable range χ triv outside, ?_⟩
    have e := L.signedEquiv D range χ triv outside
    rcases hχ with rfl | ⟨rfl, P⟩
    · rw [twist_one] at e
      exact Or.inl ⟨e⟩
    · exact Or.inr ⟨H, D, P, ⟨e⟩⟩
  · intro W _ _ K B T I x X J p Y q R h e₀ hi N S d
    obtain ⟨M, hM, ind⟩ := hi
    obtain ⟨e, F, s, add, val, total⟩ := ind d
    let L := B.group X.swap.original
    let c := (B.packet q.residual).toSupport d
    let z := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
    let a := fun b : N.Summand c.val => X.swap.old.label (N.matchOcc ⟨d,b⟩)
    let t := fun b : N.Summand c.val => (X.packet J).label (N.matchOcc ⟨d,b⟩)
    let U := fun b => SmoothRep.pullback e (L.model (N.label c.val b))
    have label (b) : M.dual (a b) = t b := by
      rw [hM]
      rfl
    have value (b : N.Summand c.val) :
        Nonempty ((F.obj (U b)).representation.Equiv (M.sharp (a b)).representation) := by
      unfold a
      change Nonempty ((F.obj (U b)).representation.Equiv (M.sharp
        (show B.S.Irr (B.P x).group from
          B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm) ▸
            (B.packet X.swap.original).label (N.matchOcc ⟨d,b⟩))).representation)
      rw [N.preserves]
      exact val _ ((S c).inc b) (Function.LeftInverse.injective ((S c).retract b))
    have : F.Additive := add
    rcases total with eqv | ⟨H, D, ⟨P⟩, ⟨eqv⟩⟩
    · exact ⟨DualImages.ofAssignment (S c) M e F s (R.ind p z) a t U
        (fun _ => Representation.Equiv.refl _) (fun b => (value b).some) label eqv.some⟩
    · exact ⟨DualImages.ofExchangedSupports (S c) M e F s (R.ind p z) a t U
        (fun _ => Representation.Equiv.refl _) (fun b => (value b).some) label D P eqv⟩

end Langlands.Endoscopy.CoTempered
