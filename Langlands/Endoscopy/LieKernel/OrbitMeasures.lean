import Langlands.Endoscopy.LieKernel.Analysis

/-! # Coherent orbit measures from self-dual Cartan measures -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Restriction of an invariant form and the orbit measure system with torus scales one. -/
def OrbitMeasuresStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (B : Pairing G),
      (∀ x : Space G, Regular G x → (B.form.restrict (Cartan G x)).Nondegenerate) ∧
      ∀ dg : Ambient G, ∃ m : Measures G dg, CoherentMeasures G dg m ∧
        ∀ x (hx : Regular G x),
          let dV := selfDualMeasure (fun v w : Cartan G x => ψ.complex (B.form v.val w.val))
          dV.IsAddHaarMeasure ∧ CartanExponential G x dV (m x hx).dh

end Langlands.Endoscopy.LieKernel
