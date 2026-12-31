import Langlands.Stabilization.Descent.CoveringExpansion

/-! # Comparing the transfer vectors after substitution -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer Filter
open scoped Classical

namespace CoveringExpansion

variable {X B Z : Tests.{0,0}} {C : Matching.SumData.{0,0,0} X B} {A : Matching X Z}
  {D : C.Y → DescentGerm.{0}} {δ : C.Y → ℂˣ} {n : C.Y → ℕ}

/-- Substitute each local coordinate vector before collecting equal labels. -/
private theorem compareCoefficients (r : Row C A D) (h : r.Coordinates n)
    (hs : ∀ y, (C.scalar y : ℂ) = (n y : ℂ)⁻¹ * (δ y : ℂ))
    (hf : ∀ y t, (D y).twisted (r.argument y t) = δ y * (D y).descended (r.argument y t)) :
    A.coeff r.parent = C.rows.coeff r.child := by
  rw [h.2]
  unfold Row.globalVector Matching.SumData.rows
  apply Finset.sum_congr rfl
  intro y _
  rw [h.1 y, Row.localVector, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matching.substitute, Finsupp.linearCombination_single, smul_smul, hf, hs, Units.val_mul]
  congr 1
  ring

end CoveringExpansion

open CoveringExpansion

/-- Equality of the common rows in source coordinates and on every source test. -/
theorem coveringExpansion : CoveringExpansionStatement := by
  intro hg X B Z C A D δ n hlaw hzero hscalar hdesc I L r hctrl hcoord
  have hlocal (y : C.Y) : ∀ᶠ i in L, ∀ t, (D y).twisted ((r i).argument y t) =
      δ y * (D y).descended ((r i).argument y t) :=
    hctrl y {x | (D y).twisted x = δ y * (D y).descended x}
      ((hg.1 (D y) (δ y) (hlaw y)).2.2.1 (hzero y))
  have heq : ∀ᶠ i in L, A.coeff (r i).parent = C.rows.coeff (r i).child := by
    filter_upwards [hcoord, eventually_all.mpr hlocal] with i hi hf
    exact CoveringExpansion.compareCoefficients (r i) hi hscalar hf
  refine ⟨heq, fun f => ?_⟩
  filter_upwards [heq] with i hi
  rw [← C.formula hdesc (r i).child f, Matching.row, hi]
  rfl

end Langlands.Stabilization.Descent
