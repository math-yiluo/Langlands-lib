import Langlands.Endoscopy.Archimedean.LeviTransport
import Langlands.Endoscopy.Archimedean.LiftInductionDescent

/-! # Unitary parabolic induction from a twisted Levi -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w y

/-- The ordinary action and every twisted operator are unitary. -/
def OmegaRepresentation.IsUnitary {G : Type u} [Group G] [TopologicalSpace G]
    {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} (π : OmegaRepresentation.{u,v,w} B ω) : Prop :=
  π.ordinary.IsUnitary ∧ ∀ γ, ∃ L : π.ordinary.Space ≃ₗᵢ[ℂ] π.ordinary.Space, ∀ x, L x = π.op γ x

/-- Multiply the twisted operators by a phase, keeping the ordinary action. -/
def OmegaRepresentation.phase {G : Type u} [Group G] [TopologicalSpace G]
    {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} (π : OmegaRepresentation.{u,v,w} B ω)
    (a : Circle) : OmegaRepresentation.{u,v,w} B ω where
  ordinary := π.ordinary
  op γ := (a : ℂ) • π.op γ
  invertible γ := (π.invertible γ).smul (Circle.toUnits a)
  left g γ x := by
    change (a : ℂ) • π.op _ x = π.ordinary.action g ((a : ℂ) • π.op γ x)
    rw [π.left, map_smul]
  right γ g x := by
    change (a : ℂ) • π.op _ x = ω g • (a : ℂ) • π.op γ _
    rw [π.right, smul_comm]

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {Y : Type y}

/-- The map of a twisted Levi into the ambient space respects both Levi
translations, and its image normalizes the unipotent radical of `P`. -/
structure IsTwistedParabolic (P : ParabolicPair R) (B : TwistedSpace G X)
    (C : TwistedSpace P.leviSubgroup Y) (ι : Y → X) : Prop where
  left : ∀ m a, ι (C.left m a) = B.left m (ι a)
  right : ∀ a m, ι (C.right a m) = B.right (ι a) m
  radical : ∀ a n, B.ad (ι a) n ∈ P.nilradicalSubgroup ↔ n ∈ P.nilradicalSubgroup

/-- In the fixed normalized induction, require positive transport of the
inducing operator at every point of the twisted Levi. -/
def IsTwistedInduction (P : ParabolicPair R) (B : TwistedSpace G X)
    {C : TwistedSpace P.leviSubgroup Y} (ι : Y → X) (ω : G →* ℂ)
    (σ : OmegaRepresentation.{u,y,w} C (ω.comp P.leviSubgroup.subtype)) (ν : P.ComplexDual)
    {δ : X} (T : TwistedIntertwiner B ω
      (P.normalizedInduction (σ.ordinary.restrictToZeroLevi P) ν) δ) : Prop :=
  ∀ a, ∃ L : σ.ordinary.Space ≃ₗᵢ[ℂ] σ.ordinary.Space, (∀ x, L x = σ.op a x) ∧
    ∃ U, Induction.IsLeviTransport P σ.ordinary ν P σ.ordinary ν (B.ad (ι a)) ω L U ∧
      ∀ x, T.extend.op (ι a) x = U x

/-- Induction with imaginary split exponent has a unique point operator in
every chart. The extended action is unitary, independent of the chart and
compatible with multiplication of the inducing operators by a phase. -/
def TwistedParabolicInductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} [TopologicalSpace X] {Y : Type y}
    (P : ParabolicPair R) (B : TwistedSpace G X) (C : TwistedSpace P.leviSubgroup Y)
    (ι : Y → X) (ω : G →* ℂ), B.IsTopological → IsTwistedParabolic P B C ι → UnitaryCharacter ω →
    ∀ (σ : OmegaRepresentation.{u,y,w} C (ω.comp P.leviSubgroup.subtype)) (ν : P.ComplexDual),
      σ.IsUnitary → (∀ Y, (ν Y).re = 0) →
      (∀ Y x, σ.ordinary.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) →
      let π := P.normalizedInduction (σ.ordinary.restrictToZeroLevi P) ν
      ∀ δ : X, (∃! T : TwistedIntertwiner B ω π δ, IsTwistedInduction P B ι ω σ ν T) ∧
        ∀ T : TwistedIntertwiner B ω π δ, IsTwistedInduction P B ι ω σ ν T →
          T.extend.IsUnitary ∧
          (∀ ε (S : TwistedIntertwiner B ω π ε), IsTwistedInduction P B ι ω σ ν S →
            ∀ γ x, S.extend.op γ x = T.extend.op γ x) ∧
          ∀ a : Circle, IsTwistedInduction P B ι ω (σ.phase a) ν (T.phase a)

end Langlands.Endoscopy.Archimedean
