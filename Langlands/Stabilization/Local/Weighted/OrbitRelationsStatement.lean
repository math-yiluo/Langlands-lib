import Langlands.Stabilization.Local.TwistedGeometric

/-! # Relations between the measured generators in II.1.5 -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- A finite relation splits by rational orbits, including at singular points.
When conjugate generators are proportional it suffices to check the same scalar
identities on the weighted forms. -/
def OrbitRelationsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
    (∀ p, Carried (M := M) (P.generator p) (pointOrbit M p) ∧
      ∀ g f, (P.generator p).val (M.tests.classOf f) = (D.A p g).orbital (P.m p g) f) ∧
    (∀ (s : Finset (rationalPoints M.G)) (c : rationalPoints M.G → ℂ),
      (∑ q ∈ s, c q • P.generator q) = 0 → ∀ p,
        (∑ q ∈ s with q ∈ pointOrbit M p, c q • P.generator q) = 0) ∧
    ((∀ p q, q ∈ pointOrbit M p → ∃ a : ℂ, P.generator q = a • P.generator p) →
      ∀ g, LinearMap.ker P.combine ≤
          LinearMap.ker (Finsupp.linearCombination ℂ (fun p => D.form p g)) ↔
        ∀ p q, q ∈ pointOrbit M p → ∀ a : ℂ,
          P.generator q = a • P.generator p → D.form q g = a • D.form p g)

#check Langlands.Stabilization.Local.Weighted.OrbitRelationsLaws

end Langlands.Stabilization.Local.Weighted
