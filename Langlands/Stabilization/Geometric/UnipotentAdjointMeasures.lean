import Langlands.Stabilization.Geometric.UnipotentOriginalPlaces

/-! # Testing the parabolic measure on a single unipotent orbit -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

/-- Absolute convergence and the orbital evaluation of the induced measure
hold before comparison with induction of distributions. The single orbital
adjoint identity is equivalent to realization by this measure. -/
def UnipotentAdjointMeasuresStatement : Prop :=
  UnipotentRadicalSupportStatement.{u,v,w,r,u} → ConjugacyMeasureStatement.{u} →
  OrbitalMeasureExpansionStatement.{u,u,u} → ParabolicConjugacyMeasureStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} {B H : Type u} [Fintype B] [Fintype H]
    (_P : UnipotentSeries A.D B) (Q : UnipotentSeries I.M.D H)
    (D : I.Integration) (hr : UnipotentRadicalCellsStatement.{u}),
    A.G.UnipotentRepresentatives A.V → I.M.T.ApproximatesSmooth →
    (∀ g : I.M.T.space, SmoothOnDomain I.M.Z I.M.V g.val ∧ CompactSupportMod I.M.Z I.M.V g.val) →
    ∀ y : H,
    let ρ := (D.parabolic Q y hr).induced
    let i := (Q.P.rep y).i
    let b := I.M.D.orbital (Q.P.rep y).orbitalClass
    let j := A.G.indices A.V (I.targetIndex Q.P y)
    IsFiniteMeasureOnCompacts ρ ∧ ConjugacyInvariant ρ ∧ (∀ᵐ a ∂ρ, a ∈ I.cells Q y) ∧
    (∀ f : A.T.space, Integrable (fun a : I.Target Q y => f.val ⟨j,a⟩) ρ ∧
      (Q.P.measure y).Converges (D.value i hr f) ∧
      (∫ a : I.Target Q y, f.val ⟨j,a⟩ ∂ρ) = (Q.P.measure y).eval (D.value i hr f)) ∧
    ((∃ N : I.RadicalMeasure Q.P y, N.measure = ρ) ↔
      ∀ f : A.T.space, (Q.P.ratio y : ℂ) * (∑ᶠ p, (I.indΓ b p).val f) =
        (Q.P.measure y).eval (D.value i hr f))

end Langlands.Stabilization.Geometric
