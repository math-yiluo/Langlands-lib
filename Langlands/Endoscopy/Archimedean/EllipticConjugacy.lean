import Langlands.Endoscopy.Archimedean.EllipticRealization

/-! # Projective comparison for conjugate elliptic lifts -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace EllipticRealization

/-- A single isometry intertwines the ordinary actions and identifies all
extended point operators up to the same phase. -/
def ProjectivelyEquivalent
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
    {P₀ P₁ : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
    {p q : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
    (N : EllipticRealization P₁ φ q) (a : Circle) : Prop :=
  ∃ Z : (p.inducedRep M.P M.levi M.ν).Space ≃ₗᵢ[ℂ] (q.inducedRep N.P N.levi N.ν).Space,
    Induction.Intertwines (p.inducedRep M.P M.levi M.ν) (q.inducedRep N.P N.levi N.ν) Z ∧
    ∀ γ x, N.T.extend.op γ (Z x) = (a : ℂ) • Z (M.T.extend.op γ x)

end EllipticRealization

/-- Under ordinary discrete series parabolic change, conjugate lifts have
projectively equivalent realizations. Each such phase compares the distribution
characters of all complex twists. -/
def EllipticConjugacyStatement : Prop :=
  Induction.DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
      {P₀ P₁ : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      {p q : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
      (N : EllipticRealization P₁ φ q), p.Conjugate q →
      (∃ a, M.ProjectivelyEquivalent N a) ∧
      ∀ a, M.ProjectivelyEquivalent N a → ∀ [MeasurableSpace G] [BorelSpace G]
        (dg : Measure G) {n : ℕ} (H : Height B n) (D E : PW.Parameter n →
          OmegaRepresentation.tests R B →ₗ[ℂ] ℂ),
        M.IsCharacterFamily dg H D → N.IsCharacterFamily dg H E →
        ∀ z f, E z f = (a : ℂ) * D z f

end Langlands.Endoscopy.Archimedean
