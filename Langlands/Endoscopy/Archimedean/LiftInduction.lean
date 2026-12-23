import Langlands.Endoscopy.Archimedean.InductionTransport

/-! # Inducing a unitary normalizer lift -/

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

/-- The ordinary representation on the zero Levi. -/
abbrev zeroLeviRep := (p.onLevi P hP).restrictToZeroLevi P

/-- Normalized induction with the given split exponent. -/
abbrev inducedRep := P.normalizedInduction (p.zeroLeviRep P hP) ν

/-- The type of transport data at the point of the lift. -/
abbrev Transport := Induction.TransportData P (p.zeroLeviRep P hP) ν Q (p.zeroLeviRep Q hQ) η
  (B.ad p.point) ω

/-- The point operator is transport by the lift followed by `J`. -/
def IsInduced (J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space)
    (T : TwistedIntertwiner B ω (p.inducedRep P hP ν) p.point) : Prop :=
  ∃ A : p.Transport P hP ν Q hQ η, (∀ x, A.op x = p.op x) ∧
    ∃ U, A.IsTransport U ∧ ∀ x, T.op x = J (U x)

end NormalizerLift

/-- Induce a normalizer lift with scalar split action. Transport exists
before choosing an ordinary intertwiner. For each fixed intertwiner the
point operator is unique and respects the circle action. -/
def LiftInductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
    (p : NormalizerLift.{u,v,w} B ω) (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi)
    (ν : P.ComplexDual) (Q : ParabolicPair R) (hQ : Q.leviSubgroup = p.levi),
    UnitaryCharacter ω → Continuous (B.ad p.point) → Continuous (B.ad p.point).symm →
    (∀ n, B.ad p.point n ∈ Q.nilradicalSubgroup ↔ n ∈ P.nilradicalSubgroup) →
    p.rep.IsUnitary → (∀ Y, (ν Y).re = 0) →
    (∀ Y x, (p.onLevi P hP).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) →
    ∃ η : Q.ComplexDual, (∀ Y, (η Y).re = 0) ∧
      (∀ Y x, (p.onLevi Q hQ).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x) ∧
      (∃ A : p.Transport P hP ν Q hQ η, (∀ x, A.op x = p.op x) ∧ ∃! U, A.IsTransport U) ∧
      ∀ J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space,
        (∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x)) →
        (∃! T, p.IsInduced P hP ν Q hQ η J T) ∧
        ∀ T, p.IsInduced P hP ν Q hQ η J T → ∀ z : Circle,
          (p.phase z).IsInduced P hP ν Q hQ η J (T.phase z)

end Langlands.Endoscopy.Archimedean
