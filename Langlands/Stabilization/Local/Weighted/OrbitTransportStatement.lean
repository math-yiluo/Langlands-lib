import Langlands.Stabilization.Local.Weighted.OrbitTransport

/-! # The scalar criterion in terms of Haar measures and the character -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted OrbitTransport
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- The measured generators transform with an explicit nonzero scalar, including
at singular points. The weighted kernel condition is equivalent to vanishing on
zero generators and transforming with precisely the same scalar. -/
def OrbitTransportLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
    (∀ p x, ∃ c, Ratio P p x c) ∧
    (∀ p x c, Ratio P p x c → factor P p x c ≠ 0 ∧
      P.generator ((rationalTwist M.α).conj x p) = factor P p x c • P.generator p) ∧
    ∀ g, LinearMap.ker P.combine ≤
        LinearMap.ker (Finsupp.linearCombination ℂ (fun p => D.form p g)) ↔
      (∀ p, P.generator p = 0 → D.form p g = 0) ∧
      (∀ p x c, Ratio P p x c →
        D.form ((rationalTwist M.α).conj x p) g = factor P p x c • D.form p g)

#check Langlands.Stabilization.Local.Weighted.OrbitTransportLaws

end Langlands.Stabilization.Local.Weighted
