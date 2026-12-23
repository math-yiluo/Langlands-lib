import Langlands.Endoscopy.LieKernel.Analysis

/-! # Weyl integration with an invariant density -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Ordinary integration and its extension to tests multiplied by invariant functions
locally constant on the regular locus, subject to absolute integrability of the product. -/
def WeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      P.WeylIntegration ∧ ∀ (N : P.Normalization) (C : Cartans G)
        (f : SchwartzBruhat (Space G)) (h : Space G → ℂ),
        (∀ (g : rationalPoints G) z, h (g • z) = h z) →
        (∀ z, ¬ Regular G z → h z = 0) →
        (∀ z, Regular G z → ∀ᶠ y in 𝓝 z, h y = h z) →
        Integrable (fun z => f.val z * h z) P.dx →
        P.WeylSum C (fun z => (↑(N.b z / N.a * lieDiscriminantFactor F z) : ℂ) * P.J z f * h z)
          (∫ z, f.val z * h z ∂P.dx)

end Langlands.Endoscopy.LieKernel
