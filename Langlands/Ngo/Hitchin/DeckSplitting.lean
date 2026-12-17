import Langlands.Ngo.Hitchin.MarkedSplitCameralProof

/-! # Geometric freeness and base change for a splitting cover -/

noncomputable section
universe u v w

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin.DeckSections

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {Y : Scheme.{u}} {P : Over Y} {H : GroupScheme Y} {F : DeckSections P H φ}

namespace IsSplitting

variable (h : F.IsSplitting)
include h

/-- The parametrization of a geometric fiber from one chosen point. -/
def deckEquiv {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ Y}
    (p : Over.mk x ⟶ P) : D ≃ (Over.mk x ⟶ P) :=
  Equiv.ofBijective (fun d => p ≫ (F.deck d).asIso.hom) <| by
    refine ⟨fun d d' hd => ?_, fun q => ?_⟩
    · exact ((h Ω x).1 p (p ≫ (F.deck d).asIso.hom)).unique rfl hd
    · obtain ⟨d, hd, _⟩ := (h Ω x).1 p q
      exact ⟨d, hd.symm⟩

/-- A deck transformation fixing a geometric point of the splitting cover is trivial. -/
theorem deck_free (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ P.left)
    (d : D) (hd : q ≫ (F.deck d).asIso.hom.left = q) : d = 1 := by
  let p : Over.mk (q ≫ P.hom) ⟶ P := Over.homMk q rfl
  apply (deckEquiv h p).injective
  change p ≫ (F.deck d).asIso.hom = p ≫ (F.deck 1).asIso.hom
  rw [map_one]
  exact (Over.OverMorphism.ext hd).trans (Category.comp_id p).symm

/-- On a geometric stabilizer for the split action, projection to the
outer group is trivial. -/
theorem right_eq_one {T : Over Y} (a : SchemeAction H T)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ Y}
    (g : SemidirectProduct W D φ) (z : Over.mk x ⟶ T ⊗ P)
    (hz : z = z ≫ (F.action a g).asIso.hom) : g.right = 1 := by
  apply F.right_eq_one_of_fixed a _ g z hz
  intro p d hp
  exact deck_free h Ω p.left d (congrArg CommaMorphism.left hp.symm)

end IsSplitting

end Langlands.Ngo.Hitchin.DeckSections
