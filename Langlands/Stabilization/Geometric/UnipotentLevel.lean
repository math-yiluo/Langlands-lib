import Langlands.Stabilization.Geometric.InvariantLevel

noncomputable section

open Langlands.Global

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.OrbitalLevis.Level

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {L : OrbitalLevis A}
    (X : L.Level S) (W : L.WeylOrders) (γ : A.D.Γ)

/-- The return formula for the elliptic coefficient, used on the whole
unipotent range. It includes finiteness at every contributing index. -/
def UnipotentFormulaAt : Prop :=
  X.full.FiniteRow (X.full.P.unramifiedOrbital X.unit) γ ∧
  (∀ i μ, (L.levi i).resΓ γ μ ≠ 0 → (X.sub i).FiniteRow (X.r i) μ) ∧
  A.C.aEll γ = X.fullRow γ + X.properRow W γ

/-- With either finite row identity in hand, the other asks exactly for
agreement of the two invariant coefficients at this index. -/
theorem formulaAt_iff_of_unipotentFormulaAt (h : X.UnipotentFormulaAt W γ) :
    X.FormulaAt W γ ↔ A.C.a γ = A.C.aEll γ := by
  exact ⟨fun H => H.2.2.trans h.2.2.symm, fun e => ⟨h.1, h.2.1, e.trans h.2.2⟩⟩

theorem unipotentFormulaAt_iff_of_formulaAt (h : X.FormulaAt W γ) :
    X.UnipotentFormulaAt W γ ↔ A.C.a γ = A.C.aEll γ := by
  exact ⟨fun H => h.2.2.trans H.2.2.symm, fun e => ⟨h.1, h.2.1, e.symm.trans h.2.2⟩⟩

end Langlands.Stabilization.Geometric.OrbitalLevis.Level
