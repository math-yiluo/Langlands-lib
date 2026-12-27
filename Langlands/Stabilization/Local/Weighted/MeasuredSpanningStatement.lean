import Langlands.Stabilization.Local.Weighted.PerturbationTransport

/-! # Generation by the measured point distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open PerturbationTransport
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z

/-- A continuous invariant with finitely many orbits per fiber gives the needed
closure finiteness. For a unitary source character this closure condition gives
generation on arbitrary carrying sets. Aligned point families then give the
measured presentation. -/
def MeasuredSpanningLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F},
    let B := rationalTwist M.α
    (∀ {T : Type z} [TopologicalSpace T] [T1Space T] (I : OrbitParameter M.α T),
      (∀ t, FiniteOrbits B (I.value ⁻¹' {t})) →
      ∀ p, FiniteOrbits B (closure (pointOrbit M p))) ∧
    ∀ {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
      {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
      (∀ x, ‖(M.D.ω x : ℂ)‖ = 1) → (∀ p, FiniteOrbits B (closure (pointOrbit M p))) →
      (∀ d O, Carried (M := M) d O → d ∈ Submodule.span ℂ (P.generator '' closure O)) ∧
      ((∀ g p x, Nonempty (Alignment D g p x)) → P.Presentation)

#check Langlands.Stabilization.Local.Weighted.MeasuredSpanningLaws

end Langlands.Stabilization.Local.Weighted
