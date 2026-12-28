import Langlands.Stabilization.Descent.NonstandardTransferFormula

/-! From local stable orbital identities to the weighted product formula of VII.5.9. -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Filter
open scoped TensorProduct Local Classical _root_.Topology

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A H : Pinned F} {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} H V}
  {D : Comparison P Q} {G : Germs D}

namespace Germs.BranchSum

/-- Local component indices and the Lie algebra tests obtained from the two descents. -/
structure Factors (B : G.BranchSum) where
  index : ∀ v, (B.R v).Y → ℕ
  degree : ∀ y, B.degree y = ∏ v, index v (y v)
  first : ∀ v, (B.R v).aux.Q → ↥(tests (P v))
  second : ∀ v, (B.R v).aux.Q → ↥(tests (Q v))

namespace Factors

variable {B : G.BranchSum} (M : B.Factors)

def coefficient (v : V) (y : (B.R v).Y) : ℂ :=
  (M.index v y : ℂ)⁻¹ * (B.delta v y : ℂ)

def localTransfer (v : V) : (B.R v).aux.Q →ₗ[ℂ] G.space v :=
  ∑ y, M.coefficient v y • (B.R v).transfer y

/-- On a common neighborhood for the rows, both stable orbital integrals
are the weighted sum of the first-side integrals of branch representatives. -/
def Orbital : Prop :=
  ∀ v a, ∃ f : (B.R v).Y → ↥(tests (P v)),
    (∀ y, ((D.data v).stableKernel (G.p v) (G.q v)).mkQ (f y) =
      (B.R v).transfer y a) ∧
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row (D.triple v) (D.dg v) (D.dh v),
      r.AtValue (G.p v) (G.q v) c →
      let s := ∑ y, M.coefficient v y * r.left.form ((D.data v).first r) (f y)
      r.left.form ((D.data v).first r) (M.first v a) = s ∧
      r.right.form ((D.data v).second r) (M.second v a) = s

/-- Compatibility of the descended stable test classes with products in the charts. -/
def Products (C : Chart U P) (E : Chart W Q) (L : Auxiliary U W)
    (t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test) : Prop :=
  ∀ a, ∃ φ ψ, U.stableClass (L.first (t a)) = U.stableClass φ ∧
    W.stableClass (L.second (t a)) = W.stableClass ψ ∧
    C.Extends (fun v => M.first v (a v)) φ ∧ E.Extends (fun v => M.second v (a v)) ψ

end Factors
end Germs.BranchSum

def NonstandardProductTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (P Q : Pins V)
    (D : Comparison P Q) (G : Germs D) (B : G.BranchSum) (M : B.Factors),
    B.total = PiTensorProduct.map M.localTransfer ∧
    (M.Orbital → ∀ (A H : Pinned F) (U : Ordinary.{u} A V) (W : Ordinary.{u} H V)
      (C : Chart U P) (E : Chart W Q) (L : Auxiliary U W)
      (t : (∀ v, (B.R v).aux.Q) → (L.system.input L.index).ordinary.Test),
      M.Products C E L t → B.Formula C E L t)

end Langlands.Stabilization.Descent.Nonstandard
