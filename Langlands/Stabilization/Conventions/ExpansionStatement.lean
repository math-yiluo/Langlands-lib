import Langlands.Stabilization.Conventions.Expansion
import Langlands.Stabilization.Coefficient.Ordinary
import Langlands.Stabilization.Ordinary.FormalReduction

/-! # Specialization of the geometric recursion and endoscopic sums -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Global Geometric Ordinary Coefficient Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u v w r

/-- At the identity twist and trivial character, compare MW's transferred terms
with Arthur's proper, stable and endoscopic distributions on common transfer data. -/
def TrivialTwistExpansionStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{0,u,w,r} D),
    let R := C.proper.reps
    letI := R.group
    letI := R.topology
    letI := R.localGroup
    letI := R.localTopology
    ∀ (A : ∀ e, GlobalData F (R.datum e).datum),
      R.L.IsReductiveModel → (∀ e, HasDiagonalCartan (R.datum e).datum.dual) →
      let M := withEllipticWeights C (fun e => mwCoefficient (A e))
      let B := withEllipticWeights C (fun e => arthurCoefficient (A e))
      (M.aEndEll = B.aEndEll ∧ M.aEnd = B.aEnd) ∧
      (∀ h, M.bEll h = B.bEll h ∧ M.b h = B.b h) ∧
      (∀ k p, M.properSum k p = B.properSum k p ∧
        M.residualCoordinates k p = B.residualCoordinates k p ∧
        M.endoscopicCoordinates k p = B.endoscopicCoordinates k p) ∧
      ((∀ e, (C.proper.aux e).MatchesBasis) →
        ∀ (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space),
          (∀ e, (C.proper.aux e).Match f (g e)) → ∀ k p,
            (B.properSum k p).val f = transferredPart C (fun e => mwCoefficient (A e)) k p g)) ∧
  (∀ {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
    {L : MatrixLGroup W} (T : TransferSystem.{v,r,w})
    (a : T.Datum → W → ComplexGL L.n) (D : ∀ e, EndoscopicDatum L.untwisted (a e))
    (A : ∀ e, GlobalData F (D e)),
    L.IsReductiveModel → (∀ e, HasDiagonalCartan (D e).dual) →
    ∀ (I : T.Test → ℂ) (hT : T.HasTransfer) (S : ∀ e, T.EndTest e → ℂ),
      (∀ e, T.TransferInvariant e (S e)) →
      ∀ (f : T.Test) (g : ∀ e, T.EndTest e), (∀ e, T.Match e f (g e)) →
        let B := { T with coeff := fun e => (arthurCoefficient (A e) : ℂ) }
        let m := fun e => (mwCoefficient (A e) : ℂ) * S e (g e)
        let P := ∑ e ∈ T.proper, m e
        (∑ e, m e) = (∑ e, B.coeff e * B.transferValue hT S e f) ∧
        B.endoscopicSum hT S f = P ∧
        B.stableForm I hT S f = I f - P ∧
        B.endoscopicForm I hT S f = P + T.self.elim 0 (fun _ => I f - P))

end Langlands.Stabilization.Conventions
