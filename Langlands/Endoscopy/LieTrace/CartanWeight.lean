import Langlands.Endoscopy.LieTrace.CartanHeight

/-! # From chamber diameters to logarithmic bounds on both Arthur weights -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w
open GMFamily

/-- Deduction of polynomial bounds in the logarithm of the discriminant
from the estimate on chamber differences. -/
def CartanWeightStatement : Prop :=
  CartanHeightStatement.{u,w} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    (x : Space G), Regular G x → StabilizerInLevi A x →
    ∀ K : Set (Space G), IsCompact K →
    ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ z : Cartan G x, Regular G z.val →
      ∀ g : rationalPoints G, g⁻¹ • z.val ∈ K →
        ‖arthurOne A g‖ ≤ c * logScale z.val ^ n ∧
        ∀ h : rationalPoints G, h⁻¹ • z.val ∈ K →
          ‖arthurTwo A g h‖ ≤ c * logScale z.val ^ n

end Langlands.Endoscopy.LieTrace
