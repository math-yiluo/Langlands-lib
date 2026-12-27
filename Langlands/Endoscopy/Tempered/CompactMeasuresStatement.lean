import Langlands.Endoscopy.Tempered.KernelRowsStatement
import Langlands.Endoscopy.Tempered.ChartClassesStatement

/-! # Volume-one regular centralizers for ordinary Lie algebra kernel rows -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel LieTrace BaseChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- The centralizer group Haar gives mass one to its largest compact open subgroup.
The additive Cartan measures are determined separately by the pairing. -/
def KernelRows.CompactNormalized {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {dg : Ambient G} (m : Measures G dg) : Prop :=
  ∀ x (hx : Regular G x), ∃ k : HasLargestCompactOpenSubgroup (torus G x), (m x hx).dh = k.haar

open KernelRows

/-- For every ambient Haar there is a unique such system of stabilizer and
quotient measures. It is coherent and gives unit-volume orbital terms. -/
def CompactMeasuresStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    (∀ dg : Ambient G, ∃! m : Measures G dg, CompactNormalized m) ∧
    (∀ {dg : Ambient G} (m : Measures G dg), CompactNormalized m → CoherentMeasures G dg m) ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CompactNormalized P.measures →
      ∀ (hp : LieTrace.Converges P) x (hx : Regular G x) (a : ℂ), (term P hp x hx a).UnitVolume

end Langlands.Endoscopy.Tempered
