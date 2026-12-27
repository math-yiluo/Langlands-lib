import Langlands.Stabilization.Local.Weighted.OrbitTransport

/-! # Detecting the character on the full rational centralizer -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted OrbitTransport
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- A measured generator is nonzero precisely on the classes with trivial
centralizer character. Covariance for all conjugators already forces vanishing
on all other classes, so it suffices to preserve finite relations. -/
def OrbitCharacterLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
    (∀ p, P.generator p ≠ 0 ↔ (rationalTwist M.α).centralizer p ≤ M.D.ω.ker) ∧
    (∀ g, LinearMap.ker P.combine ≤
        LinearMap.ker (Finsupp.linearCombination ℂ (fun p => D.form p g)) ↔
      ∀ p x c, Ratio P p x c →
        D.form ((rationalTwist M.α).conj x p) g = factor P p x c • D.form p g) ∧
    (P.Presentation ↔
      (∀ d O, Carried (M := M) d O → d ∈ Submodule.span ℂ (P.generator '' closure O)) ∧
      (∀ g p x c, Ratio P p x c →
        D.form ((rationalTwist M.α).conj x p) g = factor P p x c • D.form p g))

#check Langlands.Stabilization.Local.Weighted.OrbitCharacterLaws

end Langlands.Stabilization.Local.Weighted
