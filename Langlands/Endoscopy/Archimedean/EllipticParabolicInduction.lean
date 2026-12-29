import Langlands.Endoscopy.Archimedean.EllipticRealization
import Langlands.Endoscopy.Archimedean.TwistedParabolicInduction
import Langlands.Representation.RealReductive.FullLeviParabolic

/-! # Outer parabolic induction of elliptic Levi representations -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w y

/-- Restrict the exponent in a realization on the full Levi of `P` to the
split component of `P`. -/
def EllipticRealization.outerExponent
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {Y : Type y}
    {C : TwistedSpace P.leviSubgroup Y} {χ : P.leviSubgroup →* ℂ}
    {P₀ : ParabolicPair P.leviGroup}
    {θ : P.leviGroup.lieAlgebra ≃ₗ⁅ℝ⁆ P.leviGroup.lieAlgebra}
    {p : NormalizerLift.{u,y,w} C χ} (M : EllipticRealization P₀ θ p) : P.ComplexDual :=
  (show M.P.splitPart →ₗ[ℝ] ℂ from M.ν).comp (Submodule.inclusion (P.splitPart_le_fullLeviPair M.P))

/-- The elliptic model is unitary with the restricted imaginary exponent.
It gives a unique induced point operator in each ambient chart. -/
def EllipticParabolicInductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} [TopologicalSpace X] {Y : Type y}
    (P : ParabolicPair R) (B : TwistedSpace G X) (C : TwistedSpace P.leviSubgroup Y)
    (ι : Y → X) (ω : G →* ℂ), B.IsTopological → IsTwistedParabolic P B C ι → UnitaryCharacter ω →
    P.leviGroup.IsInnerType → ∀ (P₀ : ParabolicPair P.leviGroup)
      (θ : P.leviGroup.lieAlgebra ≃ₗ⁅ℝ⁆ P.leviGroup.lieAlgebra)
      (p : NormalizerLift.{u,y,w} C (ω.comp P.leviSubgroup.subtype))
      (M : EllipticRealization P₀ θ p),
      M.T.extend.IsUnitary ∧ (∀ Z, (M.outerExponent Z).re = 0) ∧
      (∀ Z x, M.T.extend.ordinary.action (P.splitPartExp Z) x = Complex.exp (M.outerExponent Z) • x) ∧
      ∀ δ : X, ∃! T : TwistedIntertwiner B ω
        (P.normalizedInduction (M.T.extend.ordinary.restrictToZeroLevi P) M.outerExponent) δ,
        IsTwistedInduction P B ι ω M.T.extend M.outerExponent T

end Langlands.Endoscopy.Archimedean
