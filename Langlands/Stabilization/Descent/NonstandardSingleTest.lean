import Langlands.Stabilization.Descent.CoveringChart

/-! # One auxiliary product for a prescribed first stable orbital germ -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard CoveringChart
open scoped Local Classical TensorProduct

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A H : Pinned F} {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} H V}
  {D : Comparison P Q}

/-- A cutoff in the first exponential chart. Its stable group rows are finite
linear combinations of products of Lie rows in the prescribed box. The row
coefficients are fixed before the Lie tests are specified. -/
def Germs.Localizes (G : Germs D) (C : Chart U P) : Prop :=
  ∀ S ∈ boxes G, ∃ w : U.input.stable.Index → S →₀ ℂ,
    ∀ f : TestFamily P, ∃ φ, C.Extends f φ ∧ ∀ i,
      U.input.stable.eval i (U.stableClass φ) =
        Finsupp.linearCombination ℂ
          (fun r : S => ∏ v, (D.data v).left.orbital (r.val v) (f v)) (w i)

namespace Germs.BranchSum.Factors

variable {G : Germs D} {B : G.BranchSum} (M : B.Factors)

/-- Lift a pure tensor by a tuple of local inputs. Both descents of its
product test have the designated representatives. The same second test
matches the requested first family and the first family from descent. -/
def SingleTest (C : Chart U P) (E : Chart W Q) (L : Auxiliary U W)
    (t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test) : Prop :=
  ∀ f : TestFamily P, ∃ a φ ψ,
    let h := fun v => M.first v (a v)
    let g := fun v => M.second v (a v)
    (∀ v y, y ≠ (B.R v).base → (B.R v).transfer y (a v) = 0) ∧
    (∀ v, M.localTransfer v (a v) =
      ((D.data v).stableKernel (G.p v) (G.q v)).mkQ (f v)) ∧
    B.total (PiTensorProduct.tprod ℂ a) = G.pure f ∧
    U.stableClass φ = U.stableClass (L.first (t a)) ∧
    W.stableClass ψ = W.stableClass (L.second (t a)) ∧
    C.Extends h φ ∧ E.Extends g ψ ∧ D.near h g ∧ D.near f g

end Germs.BranchSum.Factors

/-- Simultaneous lifting, and the stronger pointwise extension in a
chart with regular orbital cutoffs. -/
def NonstandardSingleTestStatement : Prop :=
  NonstandardLocalLiftStatement →
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F))
    (A H : Pinned F) (U : Ordinary.{u} A V) (W : Ordinary.{u} H V) (P Q : Pins V)
    (C : Chart U P) (E : Chart W Q) (D : Comparison P Q) (L : Auxiliary U W)
    (G : Germs D) (B : G.BranchSum) (M : B.Factors)
    (t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test),
    (∀ v, Subsingleton (B.R v).Γ) → (∀ v, (B.R v).Separates) →
    M.Orbital → M.Products C E L t →
    B.Formula C E L t ∧ M.SingleTest C E L t ∧
    (G.Localizes C →
      (∀ f, ∃ a φ ψ g, U.stableClass φ = U.stableClass (L.first (t a)) ∧
        W.stableClass ψ = W.stableClass (L.second (t a)) ∧
        C.Extends f φ ∧ E.Extends g ψ ∧ D.near f g) ∧
      D.Covers C E L.stablePairs)

end Langlands.Stabilization.Descent.Nonstandard
