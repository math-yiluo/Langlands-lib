import Langlands.GroupScheme.GLFrame.Cocycle

/-! # Recovering linear isomorphisms from the action on frames -/

universe u
open CategoryTheory
open scoped MatrixGroups

namespace Langlands.GroupScheme.GLFrame

/-- Two systems of frames for the same faithfully flat transition matrices
are carried to each other by a unique module isomorphism. -/
def RecognitionStatement : Prop :=
  ∀ (R : CommRingCat.{u}) (r : ℕ) (A : CommAlgCat.{u} R),
    (test A).hom.FaithfullyFlat → ∀ (C : Cocycle A r) (P Q : Projective R r)
      (b : Solution C P) (d : Solution C Q),
      ∃! e : P ⟶ Q, ∀ (S : CommAlgCat.{u} R) (x : A ⟶ S),
        mapFrame e (b.frame x) = d.frame x

end Langlands.GroupScheme.GLFrame
