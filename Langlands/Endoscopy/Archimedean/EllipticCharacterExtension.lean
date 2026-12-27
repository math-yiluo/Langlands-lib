import Langlands.Endoscopy.Archimedean.EllipticCoordinates
import Langlands.Endoscopy.Archimedean.EllipticRealization

/-! # Extending the choice of elliptic characters from a section -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w k

namespace EllipticSection

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P₀ : ParabolicPair R} {I : Type k} {n : ℕ}

/-- All elliptic lifts, including nonzero imaginary parameters. -/
abbrev Lifts (P₀ : ParabolicPair R) (B : TwistedSpace G X) (ω : G →* ℂ) :=
  {p : NormalizerLift.{u,v,w} B ω // p.IsElliptic P₀}

/-- Entire trace rows realized on a section of the normalized parameters. -/
def HasRows (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
    (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) (H : Height B n)
    (D : I → PW.Parameter n → OmegaRepresentation.tests R B →ₗ[ℂ] ℂ) : Prop :=
  ∀ i, ∃ M : EllipticRealization P₀ θ (s.rep i).val, M.IsCharacterFamily dg H (D i)

/-- Every row comes from an induced model, and comparison with the section
uses exactly the phase of the lift and the imaginary translation. -/
def ExtendsRows (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
    (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) (H : Height B n)
    (D : I → PW.Parameter n → OmegaRepresentation.tests R B →ₗ[ℂ] ℂ)
    (F : Lifts.{d,u,v,w} P₀ B ω → PW.Parameter n → OmegaRepresentation.tests R B →ₗ[ℂ] ℂ) : Prop :=
  ∀ p, (∃ M : EllipticRealization P₀ θ p.val, M.IsCharacterFamily dg H (F p)) ∧
    ∀ (i : I) (a : Circle) (t : PW.imaginary n),
      p.val.Conjugate (((s.rep i).val.phase a).twist H t) →
      ∀ z f, F p z f = (a : ℂ) * D i (t.val + z) f

end EllipticSection

/-- Given ordinary discrete series parabolic change, one can choose character
rows on any section. Each choice extends uniquely to all elliptic lifts. -/
def EllipticCharacterExtensionStatement : Prop :=
  Induction.DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ {P₀ : ParabolicPair R} {X : Type v} [TopologicalSpace X] {B : TwistedSpace G X}
      {ω : G →* ℂ} {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
      (δ : X) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra), B.IsTopological → UnitaryCharacter ω →
      (∀ Y, B.ad δ (R.exp Y) = R.exp (θ Y)) →
      (∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent) →
      (∃ m : ℕ, 0 < m ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[m] z = z) →
      ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
        {n : ℕ} (H : Height B n), H.SplitCoordinates R →
        (∃ D, s.HasRows θ dg H D) ∧
        ∀ D, s.HasRows θ dg H D → ∃! F, s.ExtendsRows θ dg H D F

end Langlands.Endoscopy.Archimedean
