import Langlands.Endoscopy.Archimedean.InductionMultiplier

/-! # Character changes of induced twisted operators and their traces -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace NormalizerLift

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω ω' : G →* ℂ}
  {C : Multiplier B ω ω'} {hc : ∀ γ, ‖C.factor γ‖ = 1} {p : NormalizerLift.{u,v,w} B ω}
  {P Q : ParabolicPair R} {hP : P.leviSubgroup = p.levi} {hQ : Q.leviSubgroup = p.levi}
  {ν μ : P.ComplexDual} {η ξ : Q.ComplexDual}

/-- Carry an ordinary intertwiner to the modified spaces by the two section isometries. -/
def modifyIntertwiner (V : p.Modification C hc P hP ν μ) (W : p.Modification C hc Q hQ η ξ)
    (J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space) :
    ((p.modify C hc).inducedRep Q hQ (η + ξ)).Space ≃ₗᵢ[ℂ]
      ((p.modify C hc).inducedRep P hP (ν + μ)).Space := W.symm.trans (J.trans V)

end NormalizerLift

open NormalizerLift in
/-- Multiplying a lift by a unitary multiplier carries its induced operator
to the modified one for the transported ordinary intertwiner. The same scalar
on the test function gives the trace comparison in every chart. -/
def LiftInductionMultiplierStatement : Prop :=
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
        (∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x)) →
        let J' := modifyIntertwiner V W J
        (∀ g x, J' (((p.modify C hc).inducedRep Q hQ (η + ξ)).action g x) =
          ((p.modify C hc).inducedRep P hP (ν + μ)).action g (J' x)) ∧
        ∀ T, p.IsInduced P hP ν Q hQ η J T →
          (∃! T', (p.modify C hc).IsInduced P hP (ν + μ) Q hQ (η + ξ) J' T') ∧
          ∀ T', (p.modify C hc).IsInduced P hP (ν + μ) Q hQ (η + ξ) J' T' →
            (∀ γ x, T'.extend.op γ (V x) = C.factor γ • V (T.extend.op γ x)) ∧
            ∀ [MeasurableSpace G] [BorelSpace G] (δ : X) (dg : Measure G) (f : X → ℂ) (c : ℂ),
              T'.extend.HasTrace δ dg f c ↔ T.extend.HasTrace δ dg (fun γ => C.factor γ * f γ) c

end Langlands.Endoscopy.Archimedean
