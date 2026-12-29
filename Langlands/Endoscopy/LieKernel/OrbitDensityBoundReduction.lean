import Langlands.Endoscopy.LieKernel.OrbitDensityReduction
import Langlands.Endoscopy.LieKernel.Orbitals
import Langlands.Endoscopy.LieTrace.OrbitalHowe
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights

/-! # Fourier localization and integration over truncated torus fibres -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open HarishChandraSchwartz (rationalHeight)

universe u

set_option synthInstance.maxHeartbeats 100000

/-- A unit mass test arbitrarily close to a regular point can be replaced, for
Fourier orbital evaluations on a compact set, by a test with controlled Fourier
support along the orbits. The replacement stays on the same discriminant level. -/
def OrbitFourierLocalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ) (Y L : Set (Space G)),
      IsCompact Y → IsCompact L → ∃ (B : Set (Space G)) (c : ℝ) (n : ℕ),
        IsCompact B ∧ 1 ≤ c ∧ ∀ z ∈ L, Regular G z → ∀ V ∈ 𝓝 z,
          ∃ f h : SchwartzBruhat (Space G), Function.support f.val ⊆ V ∧
            (∫ v, f.val v ∂P.dx) = 1 ∧ (∫ v, ‖h.val v‖ ∂P.dx) ≤ 1 ∧
            (∀ v ∈ Function.support h.val, Regular G v ∧
              lieDiscriminantFactor F v = lieDiscriminantFactor F z) ∧
            ∀ y ∈ Y, Regular G y → P.J y (P.hat f) = P.J y (P.hat h) ∧
              ∀ g : rationalPoints G, (P.hat h).val (g⁻¹ • y) ≠ 0 →
                ∃ a : Fˣ, a⁻¹ • (g⁻¹ • y) ∈ B ∧
                  Real.log (LocalField.residueNormalizedAbsoluteValue F (a : F)) ≤
                    c * max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F
                      (lieDiscriminant F z))) ^ n

/-- A bound for conjugators modulo the stabilizer, uniform near a regular
semisimple point, polynomial in the logarithmic radius of the target. -/
def RegularOrbitHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin (N + 1))), IsClosedSubgroup ρ →
      ∀ x, Regular G x → ∃ U ∈ 𝓝 x, ∀ B : Set (Space G), IsCompact B →
        ∃ (c : ℝ) (n : ℕ), 1 ≤ c ∧ ∀ R : ℝ, 1 ≤ R →
          ∀ y ∈ U, Regular G y → ∀ (g : rationalPoints G) (a : Fˣ),
            a⁻¹ • (g⁻¹ • y) ∈ B →
            Real.log (LocalField.residueNormalizedAbsoluteValue F (a : F)) ≤ R →
            ∃ t : torus G y, rationalHeight (F := F) ρ (t.val * g) ≤ c * R ^ n

/-- One compactly supported weight integrates to one over the stabilizer fibres
meeting a height ball, simultaneously for all points in a fixed regular patch. -/
def RegularTorusCutoffStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin (N + 1))), IsClosedSubgroup ρ →
      ∀ (dg : Ambient G) (m : Measures G dg), CoherentMeasures G dg m →
        ∀ x, Regular G x → ∃ U ∈ 𝓝 x, ∃ (c : ℝ) (n : ℕ), 1 ≤ c ∧
          ∀ R : ℝ, 1 ≤ R → ∃ w : rationalPoints G → ℂ, Continuous w ∧ HasCompactSupport w ∧
            (∀ g, ‖w g‖ ≤ c * R ^ n) ∧
            (∀ g, w g ≠ 0 → rationalHeight (F := F) ρ g ≤ c * R ^ n) ∧
            ∀ y ∈ U, ∀ (hy : Regular G y) (g : rationalPoints G),
              rationalHeight (F := F) ρ g ≤ R →
              (∫ t : torus G y, w (t.val * g) ∂(m y hy).dh) = 1

/-- Integrals over any regular torus fibre of a bounded weight supported in a
height ball have polynomial growth in the common bound on the height and norm. -/
def RegularTorusGrowthStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin (N + 1))), IsClosedSubgroup ρ →
      ∀ (dg : Ambient G) (m : Measures G dg), CoherentMeasures G dg m →
        ∃ (c : ℝ) (n : ℕ), 1 ≤ c ∧ ∀ R : ℝ, 1 ≤ R →
          ∀ w : rationalPoints G → ℂ, Continuous w → HasCompactSupport w →
            (∀ g, ‖w g‖ ≤ R) → (∀ g, w g ≠ 0 → rationalHeight (F := F) ρ g ≤ R) →
            ∀ z (hz : Regular G z) (g : rationalPoints G),
              ‖∫ t : torus G z, w (t.val * g) ∂(m z hz).dh‖ ≤ c * R ^ n

/-- Truncated integration transfers the ordinary orbital integral estimate to
the Fourier density of one orbit. -/
def OrbitDensityBoundReductionStatement : Prop :=
  LieTrace.OrbitalHoweStatement.{u} → OrbitalsStatement.{u} →
  OrbitFourierLocalizationStatement.{u} → RegularOrbitHeightStatement.{u} →
  RegularTorusCutoffStatement.{u} → RegularTorusGrowthStatement.{u} →
  OrbitDensityBoundStatement.{u}

end Langlands.Endoscopy.LieKernel
