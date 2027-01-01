import Langlands.Stabilization.Geometric.Descent.TransferColumn
import Langlands.Stabilization.Geometric.Descent.StableSupplement

/-! # Transfer in the proper and supplementary terms of geometric descent -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Stabilization.Geometric.Descent

open Transfer

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}

namespace ProperRow.Model

variable {Q : GlobalKGroup F} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {D : DistributionBasis χ S T} {C : CoefficientFamilies.{0,0,0,0} D}
    {a : D.Γ}

variable {ha : (⟨G, q.globalKernel, χ, S, T, D, C⟩ : CoefficientCase F) ∈ W.cases}
    {x : ↥(properRows (⟨G, q.globalKernel, χ, S, T, D, C⟩ : CoefficientCase F) a)}
    (X : Model ha x) (d : X.Lifts)
    {hm : C.proper.Matches} (P : ColumnData (q := q) a (X.testTransfer hm) (X.row d))
    {i : G.Index} (r : Choice F (G.component i).G)

theorem factor_eq_lower (h : ExtendedTransferStatement) (hadm : D.admissibleΓ a)
    (b : X.Unipotent d) (hb : X.value d b ≠ 0) :
    factor (A := ⟨G, q.globalKernel, χ, S, T, D, C⟩) a (X.pair d b) = P.theta * P.delta b := by
  rw [← X.entry_jordan hm d b]
  exact P.entry h hadm b hb (X.jordan d b) ((X.row d).slice.stableIndex_eval b)

/-- The term of (6.2) with its transfer entry descended to the centralizer. -/
def lowerTerm (b : X.Unipotent d) : ℂ :=
  (Nat.card (Out x) : ℂ)⁻¹ * (tamagawaFactor r : ℂ) * (tamagawaFactor (X.neutral d) : ℂ)⁻¹ *
    (Nat.card (X.components d) : ℂ)⁻¹ * X.value d b * (P.theta * P.delta b)

theorem classTerm_eq_lower (h : ExtendedTransferStatement) (hadm : D.admissibleΓ a)
    (b : X.Unipotent d) : X.classTerm d r b = X.lowerTerm d P r b := by
  unfold classTerm lowerTerm
  by_cases hb : X.value d b = 0
  · rw [hb, mul_zero, zero_mul, zero_mul]
  rw [X.factor_eq_lower d P h hadm b hb]

end ProperRow.Model

namespace TrivialQuotient.PlainStableRows.LiftedIndex

variable {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {N : CoefficientFamilies.{0,0,0,0} D} {P : PlainStableRows W N}
    {p : (globalCharacter G).Part S} {j : D.delta p} {X : P.LiftedIndex j}
    {i : D.gamma p}
    (L : ColumnData (q := globalExtension G) ⟨p, i⟩ (TestTransfer.principal D) X.term)

/-- The term of (6.3) for the distinguished datum. -/
def lowerTerm (b : ↥X.term.slice.D.Δunip) : ℂ :=
  X.ratio * X.coeff b * (L.theta * L.delta b)

theorem Common.supplement_eq_lower (H : X.Common) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (h : ExtendedTransferStatement) (hadm : D.admissibleΓ ⟨p, i⟩) :
    P.supplement ⟨p, i⟩ = ∑ᶠ b, lowerTerm L b := by
  rw [H.supplement_eq hsc i]
  apply finsum_congr
  intro b
  unfold lowerTerm
  by_cases hb : X.coeff b = 0
  · rw [hb, mul_zero, zero_mul, zero_mul]
  have hs : X.term.slice.stableIndex b ∈ X.term.slice.J.StableLabels D p :=
    X.term.slice.range_stableIndex ▸ Set.mem_range_self b
  exact congrArg (X.ratio * X.coeff b * ·) (L.entry h hadm b hb
    ⟨⟨p, X.term.slice.stableIndex b⟩, hs.1⟩ (X.term.slice.stableIndex_eval b))

end TrivialQuotient.PlainStableRows.LiftedIndex
end Langlands.Stabilization.Geometric.Descent
