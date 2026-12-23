import Langlands.Endoscopy.Archimedean.EllipticCoordinates

/-! # Elliptic lifts over an inducing representation -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

/-- Conjugacy of the inducing subgroups and unitary equivalence of the
transported representations, forgetting the normalizing point and operator. -/
def NormalizerLift.SameInducing {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    {B : TwistedSpace G X} {ω : G →* ℂ} (p q : NormalizerLift.{u,v,w} B ω) : Prop :=
  ∃ (g : G) (e : p.levi ≃* q.levi) (U : p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space),
    (∀ a : p.levi, (e a : G) * g = g * (a : G)) ∧
    ∀ (a : p.levi) x, U (p.rep.action a x) = q.rep.action (e a) (U x)

/-- For a fixed inducing pair, the indices in a normalized elliptic section
embed in the finite ordinary Weyl stabilizer. -/
def EllipticFibresStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} (B : TwistedSpace G X) (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
    ∀ {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
      (p : EllipticZero.{u,v,w,d} P₀ B ω),
      let F := {i : I | p.val.SameInducing (s.rep i).val}
      let W := weylStabilizer p.val.levi p.val.rep
      W.Finite ∧ Nonempty (F ↪ W) ∧ F.Finite

end Langlands.Endoscopy.Archimedean
