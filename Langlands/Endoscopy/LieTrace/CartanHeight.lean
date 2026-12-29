import Langlands.Endoscopy.LieTrace.WeightedOrbital

/-! # Logarithmic estimate for differences of chamber heights -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w
open GMFamily

/-- The logarithmic scale of the Lie discriminant in Waldspurger III.4–5. -/
def logScale {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (z : Space G) : ℝ :=
  max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F z)))

/-- Diameter of the projected heights over a fixed Cartan subalgebra. -/
def CartanHeightStatement : Prop :=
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
    ∃ c : ℝ, 0 < c ∧ ∀ z : Cartan G x, Regular G z.val →
      ∀ g : rationalPoints G, g⁻¹ • z.val ∈ K →
      ∀ P ∈ parabolics R a, ∀ P' ∈ parabolics R a,
        ‖chamberHeight A g P - chamberHeight A g P'‖ ≤ c * logScale z.val

end Langlands.Endoscopy.LieTrace
