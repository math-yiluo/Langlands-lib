import Langlands.Endoscopy.LieKernel.Analysis

/-! # An exponential chart reflecting all rational conjugacies -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
universe u

/-- A chart for comparing the Lie and group kernels. The chart need not have
an invariant source. The conjugating element can be any rational point. -/
structure IsTraceChart {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} (N : P.Normalization)
    (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) : Prop where
  zero : 0 ∈ e.source
  one : e 0 = 1
  exponential : ∀ X ∈ e.source, IsLieExponential G X (e X)
  conjugate : ∀ X ∈ e.source, ∀ Y ∈ e.source, ∀ g : rationalPoints G,
    e Y = g * e X * g⁻¹ ↔ Y = g • X
  measure : ∃ U ∈ 𝓝 (0 : Space G), U ⊆ e.source ∧
    ∀ V ⊆ U, IsOpen V → P.dg.val (e '' V) = ENNReal.ofReal N.a * P.dx V

/-- Existence for the measures of any normalized kernel. -/
def ExpChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (N : P.Normalization), ∃ e, IsTraceChart N e

end Langlands.Endoscopy.LieTrace
