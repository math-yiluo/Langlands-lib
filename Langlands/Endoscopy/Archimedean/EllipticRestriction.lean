import Langlands.Endoscopy.Archimedean.EllipticCoordinates

/-! # Elliptic representatives over the zero Levi -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v}

/-- The split action at a normalizing point, the exponent on the full Levi,
and an identification of the restriction to the zero Levi. -/
def NormalizerLift.OverZeroLevi {B : TwistedSpace G X} {ω : G →* ℂ}
    (p : NormalizerLift.{u,v,w} B ω) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (A : Module.End ℝ P.splitPart)
    (ν : P.ComplexDual) : Prop :=
  ∃ h : P.leviSubgroup = p.levi, p.Regular P ∧
    (∀ Y, B.ad p.point (P.splitPartExp Y) = (P.splitPartExp (A Y) : G)) ∧
    (∀ Y x, (p.onLevi P h).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) ∧
    ∃ U : p.rep.Space ≃ₗᵢ[ℂ] σ.Space, ∀ a x,
      U (((p.onLevi P h).restrictToZeroLevi P).action a x) = σ.action a (U x)

/-- Uniqueness of the normalized split character for a given periodic action
and finiteness of normalized elliptic indices over a fixed zero Levi representation. -/
def EllipticRestrictionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ P : ParabolicPair R)
    {X : Type v} (B : TwistedSpace G X) (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
    ∀ (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup)
      (Θ : Set (Module.End ℝ P.splitPart)), Θ.Finite →
      (∀ A ∈ Θ, ∃ n : ℕ, 0 < n ∧ ∀ Y, A^[n] Y = Y) →
      (∀ A ∈ Θ, ∀ (p q : EllipticZero.{u,v,w,d} P₀ B ω) ν μ,
        p.val.OverZeroLevi P σ A ν → q.val.OverZeroLevi P σ A μ →
          ∀ Y, Complex.exp (ν Y) = Complex.exp (μ Y)) ∧
      ∀ {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I),
        {i | ∃ A ∈ Θ, ∃ ν, (s.rep i).val.OverZeroLevi P σ A ν}.Finite

end Langlands.Endoscopy.Archimedean
