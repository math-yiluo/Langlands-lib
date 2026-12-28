import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Rational phases and the absolute size of ordinary Lie transfer factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace LocalDuality
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The ratio between any two nonzero factors is an exponential of a
rational class. Consequently the factor has constant norm on its support. -/
def OrdinaryPhaseStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H), OrdinaryGeometry C D →
    (∀ y x y' x', D.image y x → D.image y' x' →
      ∃ q : ℚ, D.Δ y x / D.Δ y' x' = periodExp (q : ℂ)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y x, ‖D.Δ y x‖ ≤ M) ∧ ∀ y x, D.image y x → ‖D.Δ y x‖ = M

end Langlands.Endoscopy.Generic
