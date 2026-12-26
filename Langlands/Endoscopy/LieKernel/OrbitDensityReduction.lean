import Langlands.Endoscopy.LieKernel.OrbitDensity
import Langlands.Endoscopy.LieKernel.Regular
import Langlands.Endoscopy.LieKernel.DiscriminantIntegrability

/-! # The density of one regular orbit from its regular part, bound and extension -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- On the regular locus, the Fourier transform of the normalized orbital integral at a
regular point is an invariant locally constant function: it has a density that is zero
off the regular locus, locally constant and invariant, and represents it on all tests
supported in the regular locus. -/
def OrbitRegularDensityStatement : Prop :=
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
        ∀ f : SchwartzBruhat (Space G), Function.support f.val ⊆ {z | Regular G z} →
          P.J x (P.hat f) = ∫ z, f.val z * θ z ∂P.dx

/-- A function that is locally constant on the regular locus and represents the Fourier
transform of the normalized orbital integral at a regular point on the tests supported in
the regular locus satisfies, on each compact set, the logarithmic discriminant bound. -/
def OrbitDensityBoundStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∀ x, Regular G x → ∀ θ : Space G → ℂ,
        (∀ z, Regular G z → ∀ᶠ y in 𝓝 z, θ y = θ z) →
        (∀ f : SchwartzBruhat (Space G), Function.support f.val ⊆ {z | Regular G z} →
          P.J x (P.hat f) = ∫ z, f.val z * θ z ∂P.dx) →
        ∀ L : Set (Space G), IsCompact L →
          ∃ (c : ℝ) (n : ℕ), 0 < c ∧ ∀ z ∈ L, Regular G z →
            lieDiscriminantFactor F z * ‖θ z‖ ≤
              c * max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F
                (lieDiscriminant F z))) ^ n

/-- A locally integrable function that represents the Fourier transform of the normalized
orbital integral at a regular point on the tests supported in the regular locus represents
it on all tests: the transform has no part supported on the singular set. -/
def OrbitDensityExtensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      ∀ x, Regular G x → ∀ θ : Space G → ℂ, LocallyIntegrable θ P.dx →
        (∀ f : SchwartzBruhat (Space G), Function.support f.val ⊆ {z | Regular G z} →
          P.J x (P.hat f) = ∫ z, f.val z * θ z ∂P.dx) →
        ∀ f : SchwartzBruhat (Space G), P.J x (P.hat f) = ∫ z, f.val z * θ z ∂P.dx

/-- The regular part, its discriminant bound and its extension across the singular set,
together with the regular locus and the local integrability of logarithmic powers of the
inverse half-discriminant, give `OrbitDensityStatement`. -/
def OrbitDensityReductionStatement : Prop :=
  OrbitRegularDensityStatement.{u} → OrbitDensityBoundStatement.{u} →
    OrbitDensityExtensionStatement.{u} → RegularLocusStatement.{u} →
    DiscriminantIntegrabilityStatement.{u} → OrbitDensityStatement.{u}

end Langlands.Endoscopy.LieKernel
