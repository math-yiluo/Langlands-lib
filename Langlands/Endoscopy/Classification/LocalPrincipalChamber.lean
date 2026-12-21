import Langlands.Endoscopy.Classification.LocalPrincipalClasses
import Langlands.Endoscopy.Classification.LocalPrincipalShifts

/-! # Contracting Levi representatives in a common chamber -/

namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open SimultaneousTransfer MeasureTheory
open scoped NNReal
universe g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

/-- A compact open subgroup of the radical is preserved by the twisted
adjoint action and attracts each element after finitely many iterations. -/
def Contracts (P : Descent G θ M τ) (m : M.X) : Prop :=
  ∃ V : OpenSubgroup P.chart.U, IsCompact (V : Set P.chart.U) ∧
    (∀ u ∈ V, P.chart.adU m u ∈ V) ∧
    ∀ u, ∃ n : ℕ, (P.chart.adU m)^[n] u ∈ V

/-- In a common chamber, two Levi points conjugate in the ambient group
are already conjugate in the Levi. -/
def Chamber (P : Descent G θ M τ) (C : Set M.X) : Prop :=
  (∀ m ∈ C, P.Contracts m) ∧
  ∀ u ∈ C, ∀ v ∈ C,
    (TwistedSpace.ofAut θ).IsConjugate ⊤ (P.chart.i u) (P.chart.i v) →
    (TwistedSpace.ofAut τ).IsConjugate ⊤ u v

/-- The Jacobian on a contracting representative and the comparison of
classes over a coset in the same chamber as a translated restriction. -/
def ChamberStatement : Prop :=
  ∀ {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    (P : Descent G θ M τ),
    (∀ m, P.Contracts m → ∀ a : ℝ≥0, P.chart.Jacobian m a →
      P.chart.root m ^ 2 * a = 1) ∧
    ∀ (C : Set M.X) (V : OpenSubgroup M.X) (z : Subgroup.center M.X) (h : M.X)
      (x x' : Orbit G θ) (y y' : Orbit M τ),
      P.Chamber C →
      (∀ m, m * h⁻¹ ∈ V → z.val * m ∈ C ∧
        P.chart.root (z.val * m) = P.chart.root (z.val * h)) →
      x.Corresponds (θ := θ) (τ := θ) (ContinuousMulEquiv.refl G.X) (fun _ => rfl) x' →
      Orbit.Shift z y y' → P.Extends y' x' → y'.point ∈ C →
      let L := {m : M.X | m * h⁻¹ ∈ V}
      let f := fun m => P.chart.i (z.val * m)
      (∀ m ∈ L, (TwistedSpace.ofAut θ).IsConjugate ⊤ x.point (f m) ↔
        (TwistedSpace.ofAut τ).IsConjugate ⊤ y.point m) ∧
      (y.Intersects L → P.Corresponds z.val h x y)

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent
