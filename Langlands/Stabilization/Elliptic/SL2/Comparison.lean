import Langlands.Stabilization.Elliptic.SL2.LabesseLanglands
import Langlands.Stabilization.Elliptic.SL2.Realization
import Langlands.Stabilization.Elliptic.KottwitzBoundary

/-! # The nontrivial fixed character and the matrix endoscopic element -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Coefficient GroupScheme.AlgebraicFundamentalGroup

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {E : Quadratics F}

/-- Read the point of the fixed matrix centre by evaluating its character
on the cocharacters of the actual preimage torus. -/
def Corresponds (D : TorusDatum E) (a : Choice F (group F)) : Prop :=
  ∃ (e : D.data.H.M ≃ₗ[ℤ] a.scLattice (AlgebraicClosure F))
    (j : kottwitzGroup a ≃* fixedH (slTwoDatum E.val E.property)),
    (∀ σ x, e (D.data.H.ρ σ x) = scAction a σ (e x)) ∧
    (∀ κ, (j κ).val =
      (D.data.H.eval.symm (κ.val.val.comp e.toLinearMap.toAddMonoidHom.toMultiplicative)).val) ∧
    ∀ κ, κ ≠ 1 → (j κ).val = (slTwoDatum E.val E.property).s

/-- The Tamagawa factors and the two finite divisors in the coefficient. -/
def HasCoefficientFactors (D : TorusDatum E) (a : Choice F (group F)) : Prop :=
  tauOne (centreAction a) (centreAction_open a) = D.data.G.tau ∧ D.data.G.tau = 1 ∧
  tauOne (torusAction a) (torusAction_open a) = D.data.H.tau ∧ D.data.H.tau = 2 ∧
  D.iota = (Nat.card (kottwitzGroup a) : ℚ)⁻¹ *
    (Nat.card (slTwoDatum E.val E.property).Out : ℚ)⁻¹

/-- Comparison of the sign action, fixed characters, localization kernels
and relative Tamagawa factors with the ordinary endoscopic datum of `SL₂`. -/
def ComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : Quadratics F) (p : Presentation E),
    letI : Fact (¬ IsSquare p.d) := ⟨p.nonsquare⟩
    ∀ (m : TorusModel p.d) (D : TorusDatum E),
      let a := m.choice
      (torusAction a).ker = E.val.fixingSubgroup ∧
      (scAction a).ker = E.val.fixingSubgroup ∧
      Corresponds D a ∧
      Subsingleton (CentreSha a) ∧ Subsingleton (TorusSha a) ∧
      HasCoefficientFactors D a

end Langlands.Stabilization.Elliptic.SL2
