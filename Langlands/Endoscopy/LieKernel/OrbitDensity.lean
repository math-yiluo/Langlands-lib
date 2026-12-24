import Langlands.Endoscopy.LieKernel.Analysis

/-! # Fourier transform of one regular orbital integral -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- For one regular element, the Fourier transform of its normalized orbital integral
has an invariant density, zero off the regular locus and locally constant on it, with
the distribution identity on all tests and a discriminant bound on compact sets. -/
def OrbitDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∀ x, Regular G x → ∃ θ : Space G → ℂ,
        (∀ z, ¬ Regular G z → θ z = 0) ∧
        (∀ z, Regular G z → ∀ᶠ y in 𝓝 z, θ y = θ z) ∧
        (∀ (g : rationalPoints G) z, θ (g • z) = θ z) ∧
        (∀ f : SchwartzBruhat (Space G),
          Integrable (fun z => f.val z * θ z) P.dx ∧
          P.J x (P.hat f) = ∫ z, f.val z * θ z ∂P.dx) ∧
        ∀ L : Set (Space G), IsCompact L →
          ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ z ∈ L, Regular G z →
            lieDiscriminantFactor F z * ‖θ z‖ ≤
              c * max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F
                (lieDiscriminant F z))) ^ n

end Langlands.Endoscopy.LieKernel
