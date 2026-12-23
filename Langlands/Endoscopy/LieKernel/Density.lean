import Langlands.Endoscopy.LieKernel.Analysis

/-! # Ambient densities for Fourier transforms of regular orbital integrals -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Existence of a jointly locally constant representative on regular pairs,
with a discriminant bound on compact sets and the distribution identity on all tests. -/
def DensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∃ d : Space G → Space G → ℂ,
        (∀ x z, (¬ Regular G x ∨ ¬ Regular G z) → d x z = 0) ∧
        (∀ x z, Regular G x → Regular G z →
          ∀ᶠ p : Space G × Space G in 𝓝 (x, z), d p.1 p.2 = d x z) ∧
        (∀ (g h : rationalPoints G) x z, d (g • x) (h • z) = d x z) ∧
        (∀ x, Regular G x → ∀ f : SchwartzBruhat (Space G),
          Integrable (fun z => f.val z * d x z) P.dx ∧
          P.J x (P.hat f) = ∫ z, f.val z * d x z ∂P.dx) ∧
        ∀ K L : Set (Space G), IsCompact K → IsCompact L →
          ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ x ∈ K, ∀ z ∈ L, Regular G x → Regular G z →
            lieDiscriminantFactor F z * ‖d x z‖ ≤
              c * max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F
                (lieDiscriminant F x))) ^ n *
                max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F
                  (lieDiscriminant F z))) ^ n

end Langlands.Endoscopy.LieKernel
