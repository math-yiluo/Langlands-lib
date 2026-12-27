import Langlands.Endoscopy.Archimedean.EllipticRealization
import Langlands.Endoscopy.Archimedean.MoveParabolic

/-! # Inducing conjugate lifts in corresponding chambers -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace EllipticRealization

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P₀ P₁ : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
  {p q : NormalizerLift.{u,v,w} B ω}

/-- An induced operator in an arbitrary chamber at the same Levi and
exponent, with the return intertwiner specializing strongly. -/
structure ChamberModel (N : EllipticRealization P₁ φ q) where
  source : Induction.ChamberPoint N.P
  target : Induction.ChamberPoint N.P
  image : ∀ n, B.ad q.point n ∈ target.pair.nilradicalSubgroup ↔
    n ∈ source.pair.nilradicalSubgroup
  T : TwistedIntertwiner B ω (q.inducedRep source.pair N.levi N.ν) q.point
  induced : q.IsLimitInduced source.pair N.levi N.ν target.pair N.levi N.ν T

/-- Exact unitary equivalence for the ordinary and twisted actions. -/
def EquivalentIn (M : EllipticRealization P₀ θ p) {N : EllipticRealization P₁ φ q}
    (C : ChamberModel N) : Prop :=
  ∃ Z : (p.inducedRep M.P M.levi M.ν).Space ≃ₗᵢ[ℂ]
      (q.inducedRep C.source.pair N.levi N.ν).Space,
    (∀ g x, Z ((p.inducedRep M.P M.levi M.ν).action g x) =
      (q.inducedRep C.source.pair N.levi N.ν).action g (Z x)) ∧
    ∀ γ x, C.T.extend.op γ (Z x) = Z (M.T.extend.op γ x)

end EllipticRealization

/-- A realization of a conjugate lift can be made in a chamber of the
second Levi with no phase change of the extended action. -/
def ConjugateInductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
      {P₀ P₁ : ParabolicPair R} {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      {p q : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
      (N : EllipticRealization P₁ φ q), p.Conjugate q →
      ∃ C : EllipticRealization.ChamberModel N, M.EquivalentIn C

end Langlands.Endoscopy.Archimedean
