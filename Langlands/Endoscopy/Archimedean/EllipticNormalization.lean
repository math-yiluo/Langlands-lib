import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Normalization of elliptic parameters by imaginary twists -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d

/-- Phases and imaginary twists preserve ellipticity. Every elliptic lift is
conjugate to a twist of a normalized lift, unique up to conjugacy with unique
imaginary parameter. -/
def EllipticNormalizationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {n : ℕ} (H : Height B n),
    (∀ γ, Continuous (B.ad γ)) → H.SplitCoordinates R →
    ∀ p : NormalizerLift.{u,v,w} B ω, p.IsElliptic P₀ →
      (∀ (a : Circle) (z : PW.imaginary n), ((p.phase a).twist H z).IsElliptic P₀) ∧
      ∃ (q : NormalizerLift.{u,v,w} B ω) (z : PW.imaginary n),
        q.IsEllipticZero P₀ ∧ p.Conjugate (q.twist H z) ∧
        ∀ (r : NormalizerLift.{u,v,w} B ω) (t : PW.imaginary n),
          r.IsEllipticZero P₀ → p.Conjugate (r.twist H t) → z = t ∧ q.Conjugate r

end Langlands.Endoscopy.Archimedean
