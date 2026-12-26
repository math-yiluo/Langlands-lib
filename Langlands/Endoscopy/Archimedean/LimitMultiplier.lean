import Langlands.Endoscopy.Archimedean.LiftInductionMultiplier
import Langlands.Endoscopy.Archimedean.InductionLimit

/-! # Strong specialization under a unitary multiplier -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

open NormalizerLift Langlands.Endoscopy.Archimedean.Induction in
/-- The comparison by a unitary multiplier preserves and reflects strong
specialization. Each induced operator for such a change of parabolic
transports to one for the modified data with the stated trace identity. -/
def LimitMultiplierStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω ω' : G →* ℂ}
    (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1) (p : NormalizerLift.{u,v,w} B ω)
    (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi) (ν μ : P.ComplexDual)
    (Q : ParabolicPair R) (hQ : Q.leviSubgroup = p.levi) (η ξ : Q.ComplexDual),
    C.IsShift P μ → C.IsShift Q ξ →
    ∀ (V : p.Modification C hc P hP ν μ) (W : p.Modification C hc Q hQ η ξ),
      p.IsModification C hc P hP ν μ V → p.IsModification C hc Q hQ η ξ W →
      ∀ J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space,
        let q := p.modify C hc
        let J' := modifyIntertwiner V W J
        (IsLimitIntertwiner Q (q.zeroLeviRep Q hQ) (η + ξ) P (q.zeroLeviRep P hP) (ν + μ) J' ↔
         IsLimitIntertwiner Q (p.zeroLeviRep Q hQ) η P (p.zeroLeviRep P hP) ν J) ∧
        (IsLimitIntertwiner Q (p.zeroLeviRep Q hQ) η P (p.zeroLeviRep P hP) ν J →
          ∀ T, p.IsInduced P hP ν Q hQ η J T →
          ∃! T', q.IsInduced P hP (ν + μ) Q hQ (η + ξ) J' T' ∧
            (∀ γ x, T'.extend.op γ (V x) = C.factor γ • V (T.extend.op γ x)) ∧
            ∀ [MeasurableSpace G] [BorelSpace G] (δ : X) (dg : Measure G) (f : X → ℂ) (c : ℂ),
              T'.extend.HasTrace δ dg f c ↔ T.extend.HasTrace δ dg (fun γ => C.factor γ * f γ) c)

end Langlands.Endoscopy.Archimedean
