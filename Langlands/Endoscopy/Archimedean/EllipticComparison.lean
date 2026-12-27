import Langlands.Endoscopy.Archimedean.EllipticRealization

/-! # Comparing two inducing models of one elliptic lift -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace EllipticRealization

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P₀ P₁ : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
  {p : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
  (N : EllipticRealization P₁ φ p)

/-- A strongly specializing unitary intertwiner of the ordinary inductions. -/
abbrev IsChange := Induction.IsLimitIntertwiner M.P (p.zeroLeviRep M.P M.levi) M.ν
  N.P (p.zeroLeviRep N.P N.levi) N.ν

/-- All specializing changes of parabolic identify the point operators
up to the same scalar. -/
def Compares (a : Circle) : Prop :=
  ∀ J, M.IsChange N J → ∀ x, N.T.op (J x) = (a : ℂ) • J (M.T.op x)

end EllipticRealization

/-- Ordinary parabolic change for discrete series implies comparison of
all realizations of one elliptic lift, with a unique common phase for
operators and distribution characters of all twists. -/
def EllipticComparisonStatement : Prop :=
  Induction.DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
      {P₀ P₁ : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      {p : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
      (N : EllipticRealization P₁ φ p),
      (∃ J, M.IsChange N J) ∧ (∃! a, M.Compares N a) ∧
      ∀ a, M.Compares N a → ∀ [MeasurableSpace G] [BorelSpace G]
        (dg : Measure G) {n : ℕ} (H : Height B n) (D E : PW.Parameter n →
          OmegaRepresentation.tests R B →ₗ[ℂ] ℂ),
        M.IsCharacterFamily dg H D → N.IsCharacterFamily dg H E →
        ∀ z f, E z f = (a : ℂ) * D z f

end Langlands.Endoscopy.Archimedean
