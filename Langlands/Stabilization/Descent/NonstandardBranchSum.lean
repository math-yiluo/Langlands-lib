import Langlands.Stabilization.Descent.NonstandardLocalLift
import Langlands.Stabilization.Descent.NonstandardComparison

/-! # The sum of products of local transfers in VII.5.9 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local
open scoped TensorProduct Local Classical

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P Q : Pins V} {D : Comparison P Q}

/-- Measured stable orbital germs in common parameters at the places of V. -/
structure Germs (D : Comparison P Q) where
  p : ∀ v, NilParameter (P v)
  q : ∀ v, NilParameter (Q v)
  common : ∀ v, CommonParameter (D.triple v) (D.dg v) (D.dh v) (p v) (q v)

namespace Germs

variable (G : Germs D)

abbrev space (v : V) := (D.data v).StableGerm (G.p v) (G.q v)
abbrev Tensor := ⨂[ℂ] v, G.space v

def pure (f : TestFamily P) : G.Tensor :=
  PiTensorProduct.tprod ℂ fun v => ((D.data v).stableKernel (G.p v) (G.q v)).mkQ (f v)

/-- The indexing set is a product of finite sets of local representatives.
The degree is the component index at the tuple of representatives. -/
structure BranchSum where
  R : ∀ v, (D.data v).Branches (G.p v) (G.q v)
  degree : (∀ v, (R v).Y) → ℕ
  positive : ∀ y, 0 < degree y
  base_degree : degree (fun v => (R v).base) = ∏ v, Nat.card (R v).Γ
  delta : ∀ v, (R v).Y → ℂˣ

namespace BranchSum

variable {G} (B : G.BranchSum)

abbrev Index := ∀ v, (B.R v).Y
abbrev Aux := ⨂[ℂ] v, (B.R v).aux.Q
abbrev base : B.Index := fun v => (B.R v).base

def weight (y : B.Index) : ℂ := (B.degree y : ℂ)⁻¹ * ∏ v, (B.delta v (y v) : ℂ)

def branch (y : B.Index) : B.Aux →ₗ[ℂ] G.Tensor :=
  PiTensorProduct.map fun v => (B.R v).transfer (y v)

def total : B.Aux →ₗ[ℂ] G.Tensor := ∑ y, B.weight y • B.branch y

end BranchSum
end Germs

/-- Nilpotent evaluation on first stable germs and isolation of the
distinguished tuple in the weighted transfer formula. -/
def NonstandardBranchSumStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (P Q : Pins V)
    (D : Comparison P Q) (G : Germs D), D.LocalConditions →
    (∃ e : NilTensor D.first →ₗ[ℂ] Module.Dual ℂ G.Tensor, Function.Injective e ∧
      ∀ x f, e x (G.pure f) = productEvaluation (spaces D.first) (nilSpaces D.first) f x) ∧
    ∀ B : G.BranchSum, (∀ v, Subsingleton (B.R v).Γ) → (∀ v, (B.R v).Separates) →
      B.weight B.base = (∏ v, (B.delta v (B.base v) : ℂ)) ∧
      ∃ s : G.Tensor →ₗ[ℂ] B.Aux, B.total.comp s = LinearMap.id ∧
        ∀ y, y ≠ B.base → (B.branch y).comp s = 0

end Langlands.Stabilization.Descent.Nonstandard
