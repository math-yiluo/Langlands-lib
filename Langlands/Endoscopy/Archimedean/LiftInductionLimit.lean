import Langlands.Endoscopy.Archimedean.LiftInduction
import Langlands.Endoscopy.Archimedean.ImageParabolic
import Langlands.Endoscopy.Archimedean.DiscreteParabolicChange

/-! # Twisted induction by a strongly specializing change of parabolic -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace NormalizerLift

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  (p : NormalizerLift.{u,v,w} B ω) (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi)
  (ν : P.ComplexDual) (Q : ParabolicPair R) (hQ : Q.leviSubgroup = p.levi) (η : Q.ComplexDual)

/-- Strong specialization for the ordinary intertwiner back from `Q` to `P`. -/
abbrev IsLimitChange := Induction.IsLimitIntertwiner Q (p.zeroLeviRep Q hQ) η
  P (p.zeroLeviRep P hP) ν

/-- The twisted operator comes from a strongly specializing change of parabolic. -/
def IsLimitInduced (T : TwistedIntertwiner B ω (p.inducedRep P hP ν) p.point) : Prop :=
  ∃ J, p.IsLimitChange P hP ν Q hQ η J ∧ p.IsInduced P hP ν Q hQ η J T

end NormalizerLift

/-- Given ordinary parabolic change for discrete series, inducing a lift
through the parabolic determined by the split action gives a nonempty
circle of twisted operators. Fixing the ordinary intertwiner selects one. -/
def LiftInductionLimitStatement : Prop :=
  Induction.DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
      (p : NormalizerLift.{u,v,w} B ω) (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi)
      (ν : P.ComplexDual) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
      (A : Module.End ℝ P.splitPart) (hA : A ∈ splitActions P θ),
      UnitaryCharacter ω → Continuous (B.ad p.point) → Continuous (B.ad p.point).symm →
      (∀ Y, B.ad p.point (P.splitPartExp Y) = (P.splitPartExp (A Y) : G)) →
      Induction.DiscreteData P (p.onLevi P hP) ν →
      let Q := Induction.imagePair P A hA
      (∀ J, p.IsLimitChange P hP ν Q hP ν J → ∃! T, p.IsInduced P hP ν Q hP ν J T) ∧
      (∃ T, p.IsLimitInduced P hP ν Q hP ν T) ∧
      ∀ T, p.IsLimitInduced P hP ν Q hP ν T → ∀ S,
        p.IsLimitInduced P hP ν Q hP ν S ↔ ∃! z : Circle, S = T.phase z

end Langlands.Endoscopy.Archimedean
