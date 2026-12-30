import Langlands.Endoscopy.LieTrace.CartanPair
import Langlands.Endoscopy.LieTrace.CartanWeight
import Langlands.Endoscopy.LieKernel.OrbitalBound

/-! # Absolute orbital mass and logarithmic growth for the two-test distribution -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w

/-- Normalized integral of the pointwise norm, extended by zero off the regular set. -/
def absoluteCartanPair {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (x : Space G)
    (f g : SchwartzBruhat (Space G)) (z : Cartan G x) : ℝ :=
  if h : Regular G z.val then
    let ν := (P.measures z.val h).ν
    lieDiscriminantFactor F z.val ^ 2 * ∫ p, ‖weightedPairIntegrand A z.val f g p‖ ∂ν.prod ν
  else 0

/-- Deduction of V.1(d) on one Cartan from the height, weight and ordinary orbital
bounds. Absolute values may be taken before integrating over either orbit. -/
def PairGrowthStatement : Prop :=
  OrbitalBoundStatement.{u} → CartanHeightStatement.{u,w} → CartanWeightStatement.{u,w} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ),
    IsConnectedReductive G → CoherentMeasures G P.dg P.measures →
    ∀ x : Space G, Regular G x → StabilizerInLevi A x → ∀ f g : SchwartzBruhat (Space G),
      let J := cartanPair A P x f g
      let B := absoluteCartanPair A P x f g
      (∀ z, ‖J z‖ ≤ B z) ∧
      (∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ z, B z ≤ c * logScale z.val ^ n) ∧
      ∀ dZ : Measure (Cartan G x), dZ.IsAddHaarMeasure → Integrable B dZ ∧ Integrable J dZ

end Langlands.Endoscopy.LieTrace
