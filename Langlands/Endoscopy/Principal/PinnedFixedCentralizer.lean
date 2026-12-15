import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Reductive.Pinning
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # The centralizer of the connected fixed subgroup in principal twisted endoscopy -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Principal

/-- AGIKMS, Lemma E.5.1, on complex points. The fixed subgroup is represented
on every scheme over ℂ before passing to its identity component. -/
def PinnedFixedCentralizerStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℂ))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : SplitPinning.Iso p p)
    (C : GroupScheme (Spec (CommRingCat.of ℂ))) [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (i : C ⟶ G), (endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy i →
    Subgroup.centralizer (Set.range (rationalPoints.map (identityComponentι C ≫ i))) =
      Subgroup.center (rationalPoints G)

/-- Apply the centralizer statement to any parametrization with the same image,
including a dual restriction of an L-embedding. -/
theorem PinnedFixedCentralizerStatement.of_range_eq (h : PinnedFixedCentralizerStatement)
    {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} (θ : SplitPinning.Iso p p)
    {C : GroupScheme (Spec (CommRingCat.of ℂ))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    {i : C ⟶ G} (hi : (endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy i)
    {D : Type*} (f : D → rationalPoints G)
    (hf : Set.range f = Set.range (rationalPoints.map (identityComponentι C ≫ i))) :
    Subgroup.centralizer (Set.range f) = Subgroup.center (rationalPoints G) := by
  rw [hf]
  exact h G p θ C i hi

end Langlands.Endoscopy.Principal
