import Langlands.Stabilization.Descent.NonstandardBranchSum
import Langlands.Stabilization.Descent.NonstandardDefect
import Langlands.Stabilization.Descent.NonstandardLifting

/-! Stable transfer of product tests and the discrepancy in VII.9.7. -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped TensorProduct Local Classical

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A H : Pinned F} {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} H V}
  {D : Comparison P Q}

namespace Germs

/-- The two stable classes and the tensor of first-side orbital germs.
Allow independent changes by tests with zero exponential germ. -/
def matched (G : Germs D) (C : Chart U P) (E : Chart W Q) :
    Submodule ℂ (U.input.stable.Q × W.input.stable.Q × G.Tensor) :=
  Submodule.span ℂ {x | ∃ φ ψ, x.1 = U.stableClass φ ∧ x.2.1 = W.stableClass ψ ∧
    ((∃ f g, C.Extends f φ ∧ E.Extends g ψ ∧ D.near f g ∧ x.2.2 = G.pure f) ∨
      (ExpGerm P (C.realize φ) 0 ∧ ExpGerm Q (E.realize ψ) 0 ∧ x.2.2 = 0))}

/-- The geometric compatibility on product tests. The first two coordinates
come from the same auxiliary test, the third from the weighted transfer. -/
def BranchSum.Formula {G : Germs D} (B : G.BranchSum) (C : Chart U P) (E : Chart W Q)
    (L : Auxiliary U W)
    (t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test) : Prop :=
  ∀ a, (U.stableClass (L.first (t a)), W.stableClass (L.second (t a)),
    B.total (PiTensorProduct.tprod ℂ a)) ∈ G.matched C E

end Germs

/-- The discrepancy on auxiliary product tests detects correspondence. -/
def NonstandardTransferFormulaStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A H : Pinned F) (V : Finset (Place F))
    (U : Ordinary.{u} A V) (W : Ordinary.{u} H V) (P Q : Pins V)
    (C : Chart U P) (E : Chart W Q) (D : Comparison P Q) (L : Auxiliary U W)
    (G : Germs D) (B : G.BranchSum)
    (t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test),
    D.LocalConditions → C.GermConditions → E.GermConditions →
    U.input.IsStable U.unipotent → W.input.IsStable W.unipotent →
    (∀ T, C.Represents D.dg T → FiniteSlices D.first T) →
    (∀ T, E.Represents D.dh T → FiniteSlices D.second T) →
    (∀ v, Subsingleton (B.R v).Γ) → (∀ v, (B.R v).Separates) →
    B.Formula C E L t → (D.Correspond C E ↔ ∀ a, D.difference C E L (t a) = 0)

end Langlands.Stabilization.Descent.Nonstandard
