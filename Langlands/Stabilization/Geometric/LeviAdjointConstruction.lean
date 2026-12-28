import Langlands.Stabilization.Geometric.LeviMatchedParts
import Langlands.Stabilization.Geometric.UnipotentOrbitalPullback
import Langlands.Stabilization.Geometric.UnipotentInductionMatrix

/-! # Building induction from a normalized constant term -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests Descent
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

/-- Keep the geometric embedding and use the graph of `C` for the new
constant term, with adjoint rows `d`. -/
def LeviInduction.withAdjoint {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (C : A.T.space →ₗ[ℂ] I.M.T.space) (d : I.M.D.Γ → ∀ q, A.D.U q)
    (hf : ∀ e, {q | d e q ≠ 0}.Finite)
    (he : ∀ f e, (∑ᶠ q, (d e q).val f) = I.M.D.invariant e (C f)) : LeviInduction A where
  M := I.M
  places := I.places
  embedding := I.embedding
  center := I.center
  character := I.character
  proper := I.proper
  indΓ := d
  finite := hf
  constantTerm f g := C f = g
  exists_term f := ⟨C f,rfl⟩
  evaluates f _g h := h ▸ he f

/-- The measured rational unipotent rows of the normalized average need
no separate membership hypothesis in the construction of the adjoint. -/
def LeviAdjointConstructionStatement : Prop :=
  LeviMatchedPartsStatement.{u,v,w,r} → UnipotentOrbitalPullbackStatement.{u,v,w,r} →
  UnipotentRadicalScaleTestStatement.{u,v,w,r} →
  UnipotentAdjointMeasuresStatement.{u,v,w,r} → UnipotentRadicalDetectionStatement.{u,v,w,r} →
  UnipotentRadicalSupportStatement.{u,v,w,r,u} → ConjugacyMeasureStatement.{u} →
  OrbitalMeasureExpansionStatement.{u,u,u} → ParabolicConjugacyMeasureStatement.{u} →
  UnipotentInterpolationStatement.{u,u,u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} {B H : Type u} [Fintype B] [Fintype H]
    (P : UnipotentSeries A.D B) (Q : UnipotentSeries I.M.D H)
    (D : I.Integration) (hr : UnipotentRadicalCellsStatement.{u}),
    A.G.UnipotentRepresentatives A.V → I.M.T.ApproximatesSmooth →
    (∀ g : I.M.T.space, SmoothOnDomain I.M.Z I.M.V g.val ∧ CompactSupportMod I.M.Z I.M.V g.val) →
    ∀ C : A.T.space →ₗ[ℂ] I.M.T.space, D.RepresentsOn hr Set.univ C →
    let src := fun y => I.M.D.orbital (Q.P.rep y).orbitalClass
    let tgt := fun b => A.D.orbital (P.P.rep b).orbitalClass
    (∀ e, e ∉ Set.range src → (I.M.D.invariant e).comp C ≠ 0 →
      ∃ q, I.MatchesParts e.1 q ∧ (I.M.D.invariant e).comp C ∈ A.D.U q) ↔
    ∃! d : I.M.D.Γ → ∀ q, A.D.U q,
      ∃ (hf : ∀ e, {q | d e q ≠ 0}.Finite)
        (he : ∀ f e, (∑ᶠ q, (d e q).val f) = I.M.D.invariant e (C f)),
      let J := I.withAdjoint C d hf he
      J.SemisimpleSupport ∧
      (∀ y, ∃ N : J.RadicalMeasure Q.P y, N.measure = (D.parabolic Q y hr).induced) ∧
      (∀ y e, e ∉ Set.range tgt → J.resΓ e (src y) = 0) ∧
      (∃ a : H → B → ℝ≥0, J.seriesMatrix P Q = (fun y b => ((a y b : ℝ) : ℂ)) ∧
        ∀ y, ∃ b, a y b ≠ 0) ∧
      ∀ z : H → B → ℂ, (∀ y f, OrbitalLift.value (Q.P.measure y) (C f) =
        ∑ b, z y b * OrbitalLift.value (P.P.measure b) f) ↔ z = J.seriesMatrix P Q

end Langlands.Stabilization.Geometric
