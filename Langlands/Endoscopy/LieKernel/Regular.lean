import Langlands.Endoscopy.LieKernel.Analysis

/-! # The regular locus and variation of the centralizer measures -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Regularity holds almost everywhere, also within each regular Cartan.
The rational torus class and absolute discriminant are locally constant there. -/
def RegularLocusStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    IsOpen {x | Regular G x} ∧
    (∀ dX : Measure (Space G), dX.IsAddHaarMeasure → ∀ᵐ x ∂dX, Regular G x) ∧
    ∀ x, Regular G x →
      (∀ dV : Measure (Cartan G x), dV.IsAddHaarMeasure →
        ∀ᵐ v ∂dV, Regular G v.val ∧ torus G v.val = torus G x) ∧
      (∀ᶠ y in 𝓝 x, Regular G y ∧ lieDiscriminantFactor F y = lieDiscriminantFactor F x ∧
        ∃ g, SendsTorus G x y g)

/-- The factors exist before the kernel is constructed. For coherent measures
the toral factor is constant on conjugacy classes of tori and locally constant. -/
def NormalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      Nonempty P.Normalization ∧ ∀ N : P.Normalization,
        (∀ M : P.Normalization, M.a = N.a ∧ ∀ x, Regular G x → M.b x = N.b x) ∧
        (∀ x y, Regular G x → Regular G y → ∀ g, SendsTorus G x y g → N.b x = N.b y) ∧
        (∀ x, Regular G x → ∀ᶠ y in 𝓝 x, N.b y = N.b x)

def RegularStatement : Prop := RegularLocusStatement.{u} ∧ NormalizationStatement.{u}

end Langlands.Endoscopy.LieKernel
