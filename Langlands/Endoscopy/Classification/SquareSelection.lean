import Langlands.Endoscopy.Classification.SquareForms

/-! # Auxiliary square tests for prescribed Hermitian characters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Hecke
open scoped ComplexConjugate Classical
universe g r o

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- Hermitian symmetry of a character on the full group. -/
def HermitianTrace (π : H.Irr.{g,r}) : Prop :=
  ∀ f, H.theta π (TestFunction.adjoint f) = conj (H.theta π f)

/-- A full Hecke square plus its component sign twist. -/
def IsIdentitySquare (t : H.IdentityTest) : Prop :=
  ∃ (χ : H.X →* ℂˣ), IsOpen (χ.ker : Set H.X) ∧
    ∃ hl : IsLocallyConstant (fun x => (χ x : ℂ)), (∀ x, ‖(χ x : ℂ)‖ = 1) ∧
    ∃ (hn : ∀ x, x ∉ H.identity → (χ x : ℂ) = -1) (f : SchwartzBruhat H.X),
      t = H.identitySquare χ hl hn f

/-- Coincidence after restriction to the permitted local tests. -/
def SameRestriction (π ρ : H.Irr.{g,r}) : Prop :=
  ∀ b : H.IdentityTest, H.theta π b.val = H.theta ρ b.val

end LocalGroup

/-- A finite auxiliary family admits a square selector up to equality
on the identity component. Only the selected trace must be Hermitian. -/
def SquareSelectionStatement : Prop :=
  ∀ (H : LocalGroup.{g}) [H.haar.Regular] [H.haar.IsMulRightInvariant],
    (H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) →
    ∀ (J : Type o) [Fintype J] (π : J → H.Irr.{g,r}) (j : J), H.HermitianTrace (π j) →
    ∀ c : ℝ, 0 < c → ∃ t : H.IdentityTest, H.IsIdentitySquare t ∧
      ∀ i, H.theta (π i) t.val = if H.SameRestriction (π i) (π j) then (c : ℂ) else 0

end Langlands.Endoscopy.Classification
