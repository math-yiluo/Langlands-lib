import Langlands.Endoscopy.Data.Basic
import Langlands.Endoscopy.SimultaneousTransfer.Bifactor

/-! # Frobenius splitting of an unramified endoscopic extension -/

noncomputable section
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Data Parameter SimultaneousTransfer Weil.Local.SepClosed
universe u

/-- The unramified section, coordinates and multiplication law of LMW §2.6.
For an abelian dual group the action is independent of the lift. -/
def UnramifiedSplittingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (L : TwistedMatrixLGroup (WeilSide F)) (a : WeilSide F → ComplexGL L.n)
    (D : EndoscopicDatum L a),
    (∀ w ∈ localInertia F (AlgebraicClosure F), (1, w) ∈ D.group) →
    ∀ τ : WeilSide F, localDegreeInt F (AlgebraicClosure F) τ = 1 →
    (∃ h, (h, τ) ∈ D.group) ∧
    ∀ h, (h, τ) ∈ D.group →
    let d := localDegreeInt F (AlgebraicClosure F)
    ∃ (s : WeilSide F →ₜ* D.group) (e : D.group ≃ₜ (D.dual × WeilSide F)),
      (∀ w, (s w).val = (h ^ d w, w)) ∧
      (∀ w ∈ localInertia F (AlgebraicClosure F), (s w).val = (1, w)) ∧
      (∀ x, (e x).2 = x.val.2 ∧ (e x).1.val = x.val.1 * (h ^ d x.val.2)⁻¹) ∧
      (∀ (x : D.dual) w, (e.symm (x, w)).val = (x.val * h ^ d w, w)) ∧
      (∀ x y, (e (x * y)).1.val =
        (e x).1.val * (h ^ d x.val.2 * (e y).1.val * (h ^ d x.val.2)⁻¹)) ∧
      ((∀ x y : D.dual, x * y = y * x) →
        ∀ (x : D.group) (z : D.dual), x.val.1 * z.val * x.val.1⁻¹ =
          h ^ d x.val.2 * z.val * (h ^ d x.val.2)⁻¹)

end Langlands.Endoscopy.Transfer.UnitLemma
