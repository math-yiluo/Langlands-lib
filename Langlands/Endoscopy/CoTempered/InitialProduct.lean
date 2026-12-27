import Langlands.Representation.Plancherel.NormalizedProductInduction

/-! # Product terms in the Levi alternating operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General Plancherel SmoothRep _root_.CategoryTheory
universe g r

/-- Normalized Jacquet restriction of an external tensor and the resulting term
of the alternating operator, for the product parabolic. -/
def InitialProductStatement : Prop :=
  ∀ {G H : Type g} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [LocallyCompactSpace G] [LocallyCompactSpace H]
    [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    {P M U : Subgroup G} {Q N V : Subgroup H}
    (h : IsSemidirectDecomposition P M U) (k : IsSemidirectDecomposition Q N V)
    (hu : IsClosed (U : Set G)) (hv : IsClosed (V : Set H))
    (A : SmoothRep.{0,g,max g r} ℂ G) (B : SmoothRep.{0,g,max g r} ℂ H),
    Nonempty ((jacquetFunctor (h.prod k) (hu.prod hv)).obj (binaryExternalObject A B) ≅
      productLeviObject ((jacquetFunctor h hu).obj A) ((jacquetFunctor k hv).obj B)) ∧
    (∀ [CompactSpace (Induction.LeftQuotient P)] [CompactSpace (Induction.LeftQuotient Q)],
      Nonempty ((inductionJacquetFunctor.{g,r} (h.prod k) (hu.prod hv)).obj
        (binaryExternalObject A B) ≅ binaryExternalObject
          ((inductionJacquetFunctor.{g,r} h hu).obj A)
          ((inductionJacquetFunctor.{g,r} k hv).obj B)))

end Langlands.Endoscopy.CoTempered
