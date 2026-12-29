import Langlands.Endoscopy.LieTrace.WeightedPair

/-! # Variation and convergence of the regular two-test integral on a Cartan -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer
open Langlands.TraceFormula.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u w
open Filter _root_.Topology

open Classical in
/-- The regular two-test coefficient on a fixed Cartan, extended by zero. -/
def cartanPair {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (A : ArthurHeights (Iso.refl G) (Iso.refl M) R a)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (x : Space G)
    (f g : SchwartzBruhat (Space G)) (z : Cartan G x) : ℂ :=
  if h : Regular G z.val then regularWeightedPair A P.measures z.val h f g else 0

/-- Logarithmic growth on the regular part of a Cartan, with the normalized absolute value. -/
def CartanLogBound {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (x : Space G) (J : Cartan G x → ℂ) : Prop :=
  ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ z : Cartan G x, Regular G z.val →
    ‖J z‖ ≤ c * max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F
      (lieDiscriminant F z.val))) ^ n

/-- Local constancy along the regular part, uniform compact support with the first
argument fixed, measurability, and the implication of a logarithmic bound. -/
def CartanPairStatement : Prop :=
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
    ∀ x : Space G, Regular G x → StabilizerInLevi A x → ∀ f : SchwartzBruhat (Space G),
    ∃ C : Set (Cartan G x), IsCompact C ∧ ∀ g : SchwartzBruhat (Space G),
      let J := cartanPair A P x f g
      Function.support J ⊆ C ∧
      (∀ z : Cartan G x, Regular G z.val → ∀ᶠ w in 𝓝 z, J w = J z) ∧
      Measurable J ∧
      ∀ dZ : Measure (Cartan G x), dZ.IsAddHaarMeasure → CartanLogBound x J → Integrable J dZ

end Langlands.Endoscopy.LieTrace
