import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights

/-! # Polynomial growth of height balls in a regular centralizer -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarishChandraSchwartz MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- The restriction of the ambient logarithmic matrix height to the centralizer of
a regular semisimple Lie algebra element has polynomial sublevel volume. -/
def TorusHeightBallVolumeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {x : Space G}, Regular G x →
    ∀ (dt : Measure (torus G x)) [dt.IsHaarMeasure]
      {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
      (ρ : MatrixRepresentation G n), IsClosedSubgroup ρ →
        ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ N : ℝ, 0 ≤ N →
          dt.real {t | rationalHeight (F := F) ρ t.val ≤ N} ≤ A * (N + 1) ^ d

end Langlands.Endoscopy.LieKernel
