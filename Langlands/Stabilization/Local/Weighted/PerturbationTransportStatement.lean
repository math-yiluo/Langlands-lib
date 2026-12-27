import Langlands.Stabilization.Local.Weighted.PerturbationTransport

/-! # Transport of the measured perturbed integrals and their limits -/

noncomputable section
open Filter Topology
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open OrbitTransport PerturbationTransport
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

/-- The form on conjugate points is compatible with all relations among the
measured input generators when the perturbation charts are aligned. -/
def PerturbationTransportLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
    (∀ g p x (E : Alignment D g p x) c, Ratio (atRow P g) p x c →
      let q := (rationalTwist M.α).conj x p
      let A := D.A p g
      let B := D.A q g
      (∀ᶠ t in 𝓝[A.directions] 1, ∀ l f,
        B.D.perturbedJ B.jordan B.C B.measure (G g).D.ω f (E.parameter t) (E.levi l) =
          factor (atRow P g) p x c * A.D.perturbedJ A.jordan A.C A.measure (G g).D.ω f t l) ∧
      D.form q g = factor (atRow P g) p x c • D.form p g) ∧
    ((∀ g p x, Nonempty (Alignment D g p x)) →
      (∀ g, LinearMap.ker P.combine ≤
        LinearMap.ker (Finsupp.linearCombination ℂ (fun p => D.form p g))) ∧
      (P.Presentation ↔ ∀ d O, Carried (M := M) d O →
        d ∈ Submodule.span ℂ (P.generator '' closure O)))

#check Langlands.Stabilization.Local.Weighted.PerturbationTransportLaws

end Langlands.Stabilization.Local.Weighted
