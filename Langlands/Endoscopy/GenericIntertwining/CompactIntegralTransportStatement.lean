import Langlands.Endoscopy.GenericIntertwining.ParabolicTransport
import Langlands.Endoscopy.GenericIntertwining.RationalCompactInput

/-! # Transfer of initial rationality to a family of parabolics -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Plancherel

universe u v w z j

/-- Each pair may be realized on its own isomorphic group. The compact subgroup
on the target side is fixed, and the norm families need only have matching kernels. -/
def CompactIntegralTransportStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {ι : Type j} (std : ι → Parabolic H) (i : ι) (K : Subgroup H)
    {J : Type z} (ξ : J → (std i).M →* ℝ≥0ˣ),
    IsCompact (K : Set H) → IsOpen (K : Set H) →
    (∀ D ∈ parabolicsWithLevi std (std i).M, ∀ x : H, ∃ p ∈ D.P, ∃ k ∈ K, x = p * k) →
    (∀ D ∈ parabolicsWithLevi std (std i).M, ∀ E ∈ parabolicsWithLevi std (std i).M,
      ∃ (G : Type u) (_g : Group G) (_t : TopologicalSpace G)
        (_lc : LocallyCompactSpace G) (_na : NonarchimedeanGroup G)
        (e : H ≃ₜ* G) (M : Subgroup G) (P Q : LeviParabolic M)
        (t : D.toParabolic.Transport e P.toParabolic) (_s : E.toParabolic.Transport e Q.toParabolic)
        (K' : Subgroup G) (I : Type w) (η : I → M →* ℝ≥0ˣ),
        (∀ x, x ∈ K ↔ e x ∈ K') ∧
        commonNormKernel (fun i => (η i).comp t.leviEquiv.toMonoidHom) = commonNormKernel ξ ∧
        ∀ A : SmoothRep.{0,u,v} ℂ M, A.IsAdmissible → A.HasFiniteLength →
          ∃ (_m : MeasurableSpace (WeylQuotient P.N Q.N 1)) (_b : BorelSpace (WeylQuotient P.N Q.N 1))
            (μ : Measure (WeylQuotient P.N Q.N 1)), μ ≠ 0 ∧ IsFiniteMeasureOnCompacts μ ∧
            (∀ n : Q.N, MeasurePreserving
              (QuotientIntegration.rightTranslate ((movedRadical P.N 1).subgroupOf Q.N) n) μ μ) ∧
            P.RationalOnCompact Q K' A.representation η μ) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (std i).M V),
      Langlands.IsAdmissible π → π.IsIrreducible → HasRationalCompactIntegrals std i π ξ

end Langlands.Endoscopy.GenericIntertwining
