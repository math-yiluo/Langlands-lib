import Langlands.Endoscopy.LieKernel.OrbitDensityReduction
import Langlands.Endoscopy.LieTrace.OrbitalHowe

/-! # Truncation and overlap for the adjoint action -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Truncate integration over the group near one regular semisimple orbit. The normalized
mass of each bounded translate of its centralizer is close to one. After normalization,
only polynomially many double cosets are needed to reach an expanding compact set. -/
def CartanTruncationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ x, Regular G x → ∀ (dt : Measure (torus G x)), dt.IsHaarMeasure →
      ∃ U ∈ 𝓝 x, ∀ (a : F), a ≠ 0 → Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) →
        ∀ B : Set (Space G), IsCompact B →
          ∃ (K : Subgroup (rationalPoints G)) (A : ℝ) (d : ℕ),
            IsCompact (K : Set (rationalPoints G)) ∧ IsOpen (K : Set (rationalPoints G)) ∧
            0 < A ∧ ∀ (n : ℕ) (C : Set (rationalPoints G)), IsCompact C → ∀ ε : ℝ, 0 < ε →
              ∃ (D : Set (rationalPoints G)) (m : ℝ) (s : Finset (rationalPoints G)),
                IsCompact D ∧ IsOpen D ∧ 0 < m ∧
                (∀ b ∈ C, ∀ c ∈ C,
                  |dt.real {t | b * t.val * c ∈ D} - m| ≤ ε * m) ∧
                (s.card : ℝ) ≤ A * ((n : ℝ) + 1) ^ d * m ∧
                ∀ g ∈ D, (∃ y ∈ U, a ^ n • (g⁻¹ • y) ∈ B) →
                  ∃ r ∈ s, g ∈ DoubleCoset.doubleCoset r K K

/-- At level `a ^ n` one can cut out the singular locus by clopen sets. Their volumes
inside adjoint overlaps decay geometrically even after multiplication by the volume of
the corresponding group double coset. -/
def AdjointOverlapStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (dg : Ambient G) (dx : Measure (Space G)), dx.IsAddHaarMeasure →
      ∀ (a : F), a ≠ 0 → Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) →
        ∃ (E : ℕ → Set (Space G)) (M : Set (Space G)), M ∈ 𝓝 0 ∧
          (∀ n, IsClopen (E n)) ∧
          (∀ n z, ¬ Regular G z → z ∈ E n) ∧
          (∀ᵐ z ∂dx, ∀ᶠ n in atTop, z ∉ E n) ∧
          (∀ n z, ∀ v ∈ M, z + a ^ n • v ∈ E n ↔ z ∈ E n) ∧
          ∀ B : Set (Space G), IsCompact B → ∀ K : Subgroup (rationalPoints G),
            IsCompact (K : Set (rationalPoints G)) → IsOpen (K : Set (rationalPoints G)) →
            ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (g : rationalPoints G),
              dg.val.real (DoubleCoset.doubleCoset g K K) *
                dx.real {z | z ∈ B ∧ z ∈ E n ∧ g • z ∈ B} ≤ A * ρ ^ n

/-- The geometric estimates and Howe finiteness imply that the transform has no
singular part. -/
def OrbitalTruncationReductionStatement : Prop :=
  CartanTruncationStatement.{u} → AdjointOverlapStatement.{u} →
  LieTrace.OrbitalHoweStatement.{u} → OrbitDensityExtensionStatement.{u}

end Langlands.Endoscopy.LieKernel
