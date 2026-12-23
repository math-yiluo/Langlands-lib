import Langlands.Endoscopy.LieKernel.Analysis

/-! # The Fourier kernel of a torus -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For a torus the orbital integral is scaled evaluation. The scale cancels
in the Fourier kernel, which is the positive-sign bicharacter. -/
def TorusTestStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], GroupScheme.IsTorus G →
    (∀ x, Regular G x ∧ lieDiscriminantFactor F x = 1 ∧ weylOrder G x = 1) ∧
    ∀ ψ : UnitaryAdditiveCharacter F,
      (∀ dg : Ambient G, ∃ P : Kernel G ψ, P.dg = dg ∧ P.IsKernel) ∧
      ∀ P : Kernel G ψ, P.IsKernel →
        (∀ (N : P.Normalization) x (f : SchwartzBruhat (Space G)),
          P.J x f = (↑(N.a / N.b x) : ℂ) * f.val x) ∧
        ∀ x z, P.iHat x z = ψ.complex (P.pairing.form x z)

end Langlands.Endoscopy.LieKernel
