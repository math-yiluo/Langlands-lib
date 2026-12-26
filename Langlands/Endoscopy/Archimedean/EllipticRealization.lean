import Langlands.Endoscopy.Archimedean.LiftInductionLimit
import Langlands.Endoscopy.Archimedean.LimitMultiplier
import Langlands.Endoscopy.Archimedean.NormalizerSplit

/-! # Elliptic inducing models and their twisted distribution characters -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}

/-- A choice of the inducing data of an elliptic lift, with the point operator
specified up to the choice of strongly specializing change of parabolic. -/
structure EllipticRealization (P₀ : ParabolicPair R) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
    (p : NormalizerLift.{u,v,w} B ω) where
  minimal : P₀.IsMinimal
  essential : p.Essential
  P : ParabolicPair R
  levi : P.leviSubgroup = p.levi
  ν : P.ComplexDual
  standard : P₀.leviSubgroup ≤ P.leviSubgroup
  regular : p.Regular P
  discrete : Induction.DiscreteData P (p.onLevi P levi) ν
  full : FullCommutant P (p.onLevi P levi) ν
  A : Module.End ℝ P.splitPart
  action : A ∈ splitActions P θ
  split : ∀ Y, B.ad p.point (P.splitPartExp Y) = (P.splitPartExp (A Y) : G)
  T : TwistedIntertwiner B ω (p.inducedRep P levi ν) p.point
  induced : p.IsLimitInduced P levi ν (Induction.imagePair P A action) levi ν T

namespace EllipticRealization

variable {P₀ : ParabolicPair R} {θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
  {p : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) {n : ℕ} (H : Height B n)
  (D : PW.Parameter n → OmegaRepresentation.tests R B →ₗ[ℂ] ℂ)

/-- Each complex twist has a distribution character, computed in every chart. -/
def IsCharacterFamily : Prop :=
  ∀ z, OmegaRepresentation.IsTestDistribution R B (D z) ∧
    ∀ γ (f : OmegaRepresentation.tests R B),
      (M.T.extend.modify (H.twist ω z)).HasTrace γ dg f.val (D z f)

/-- Realize the imaginary translate by induction of the twisted lift and
compare its entire collection of complex twists with the original traces. -/
def RealizesTranslations : Prop :=
  ∀ t : PW.imaginary n,
    let q := p.twist H t
    let Q := Induction.imagePair M.P M.A M.action
    ∃ μ : M.P.ComplexDual, (H.twist ω t).IsShift M.P μ ∧
    ∃ V : p.Modification (H.twist ω t) (H.twist_norm ω t) M.P M.levi M.ν μ,
      p.IsModification (H.twist ω t) (H.twist_norm ω t) M.P M.levi M.ν μ V ∧
    ∃ S : TwistedIntertwiner B ω (q.inducedRep M.P M.levi (M.ν + μ)) q.point,
      (∀ γ x, S.extend.op γ (V x) = (H.twist ω t).factor γ • V (M.T.extend.op γ x)) ∧
      ∀ a : Circle, (q.phase a).IsElliptic P₀ ∧
        (q.phase a).IsLimitInduced M.P M.levi (M.ν + μ) Q M.levi (M.ν + μ) (S.phase a) ∧
        ∀ (z : PW.Parameter n) (γ : X) (f : OmegaRepresentation.tests R B),
          ((S.phase a).extend.modify (H.twist ω z)).HasTrace γ dg f.val
            ((a : ℂ) * D (t.val + z) f)

end EllipticRealization

/-- Realize the elliptic parameters using the ordinary parabolic change theorem.
For each realization, existence and translation of the distribution characters
are independent of that analytic premise. -/
def EllipticRealizationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (δ : X)
    (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (ω : G →* ℂ) (p : NormalizerLift.{u,v,w} B ω),
    (Induction.DiscreteParabolicChangeStatement.{d,u,w} →
      R.IsConnectedRealPoints → R.IsInnerType → B.IsTopological → UnitaryCharacter ω →
      (∀ Y, B.ad δ (R.exp Y) = R.exp (θ Y)) →
      (∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent) →
      (∃ m : ℕ, 0 < m ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[m] z = z) →
      (p.IsElliptic P₀ ↔ Nonempty (EllipticRealization P₀ θ p))) ∧
    ∀ (M : EllipticRealization P₀ θ p) [MeasurableSpace G] [BorelSpace G]
      (dg : Measure G) [dg.IsHaarMeasure] {n : ℕ} (H : Height B n),
      (∃! D, M.IsCharacterFamily dg H D) ∧
      ∀ D, M.IsCharacterFamily dg H D → M.RealizesTranslations dg H D

end Langlands.Endoscopy.Archimedean
