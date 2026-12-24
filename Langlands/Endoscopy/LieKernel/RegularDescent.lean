import Langlands.Endoscopy.LieKernel.Analysis

/-! # Lifting tests from a regular Cartan -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Prescribe the normalized orbital integral on a compact open subset of a regular
Cartan meeting every rational orbit at most once. The transformed orbital integral
is an integral over that subset for the self-dual measure of the Cartan. -/
def RegularDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
    P.IsKernel → ∀ y : Space G, Regular G y →
    ∀ U : Set (Cartan G y), IsOpen U → IsCompact U →
    (∀ z ∈ U, Regular G z.val ∧ torus G z.val = torus G y) →
    (∀ z ∈ U, ∀ w ∈ U, ∀ g : rationalPoints G, g • z.val = w.val → z = w) →
    ∀ φ : Cartan G y → ℂ, (∀ z ∈ U, ∀ᶠ w in 𝓝 z, φ w = φ z) →
      let S := {v : Space G | ∃ z ∈ U, ∃ g : rationalPoints G, g • z.val = v}
      ∃ f : SchwartzBruhat (Space G), tsupport f.val ⊆ S ∧
        (∀ z ∈ U, ∀ g : rationalPoints G, P.J (g • z.val) f = φ z) ∧
        (∀ v ∉ S, P.J v f = 0) ∧
        ∀ x : Space G, Regular G x →
          IntegrableOn (fun z : Cartan G y => P.iHat x z.val * φ z) U (P.dZ y) ∧
          P.J x (P.hat f) = ∫ z in U, P.iHat x z.val * φ z ∂P.dZ y

end Langlands.Endoscopy.LieKernel
