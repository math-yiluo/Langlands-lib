import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-! # Containment for the two maximal standard folded Levi types of A₃ -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.UnitaryFourLevis

abbrev Diagonal := Fin 4 → ℝ

/-- The trace-zero representatives modulo constant vectors. -/
def reduced : Submodule ℝ Diagonal where
  carrier := {x | x 0 + x 1 + x 2 + x 3 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
    linarith
  smul_mem' := by
    intro c x hx
    change x 0 + x 1 + x 2 + x 3 = 0 at hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← mul_add, hx, mul_zero]

theorem trace_zero_representative (x : Diagonal) : ∃! t : ℝ, (fun i => x i - t) ∈ reduced := by
  refine ⟨(x 0 + x 1 + x 2 + x 3) / 4, ?_, ?_⟩
  · simp only [reduced, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    linarith
  · intro t ht
    change x 0 - t + (x 1 - t) + (x 2 - t) + (x 3 - t) = 0 at ht
    linarith

/-- The wall on which a root `eᵢ - eⱼ` vanishes. -/
def wall (i j : Fin 4) : Submodule ℝ Diagonal where
  carrier := {x | x i = x j}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    exact congrArg₂ (· + ·) (show x i = x j from hx) (show y i = y j from hy)
  smul_mem' := by
    intro c x hx
    exact congrArg (c • ·) (show x i = x j from hx)

/-- Fixed points of the diagram action `x ↦ -reverse x`. -/
def fixed : Submodule ℝ Diagonal where
  carrier := {x | ∀ i, x i = -x i.rev}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [Pi.add_apply, Pi.add_apply, hx i, hy i, neg_add]
  smul_mem' := by
    intro c x hx i
    rw [Pi.smul_apply, Pi.smul_apply, hx i, smul_neg]

/-- The split `(1,2,1)` block centre modulo scalars. -/
def middle := reduced ⊓ wall 1 2

/-- The split `(2,2)` block centre modulo scalars. -/
def pairs := reduced ⊓ wall 0 1 ⊓ wall 2 3

theorem mem_middle (x : Diagonal) : x ∈ middle ↔
    x 1 = x 2 ∧ x 3 = -x 0 - 2 * x 1 := by
  change (x 0 + x 1 + x 2 + x 3 = 0 ∧ x 1 = x 2) ↔ _
  constructor <;> rintro ⟨h, k⟩
  · exact ⟨k, by linarith⟩
  · exact ⟨by linarith, h⟩

theorem mem_pairs (x : Diagonal) : x ∈ pairs ↔
    x 1 = x 0 ∧ x 2 = -x 0 ∧ x 3 = -x 0 := by
  change ((x 0 + x 1 + x 2 + x 3 = 0 ∧ x 0 = x 1) ∧ x 2 = x 3) ↔ _
  constructor
  · rintro ⟨⟨h, k⟩, l⟩
    exact ⟨k.symm, by linarith, by linarith⟩
  · rintro ⟨h, k, l⟩
    exact ⟨⟨by linarith, h.symm⟩, by linarith⟩

theorem mem_fixed_middle (x : Diagonal) : x ∈ middle ⊓ fixed ↔
    x 1 = 0 ∧ x 2 = 0 ∧ x 3 = -x 0 := by
  rw [Submodule.mem_inf, mem_middle]
  constructor
  · rintro ⟨⟨h, k⟩, hx⟩
    have h' : x 1 = -x 2 := hx (1 : Fin 4)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h, k, l⟩
    refine ⟨⟨h.trans k.symm, by rw [h, l]; simp⟩, ?_⟩
    intro i
    fin_cases i <;> simp [Fin.rev, h, k, l]

theorem pairs_fixed : pairs ⊓ fixed = pairs := by
  apply inf_eq_left.mpr
  intro x hx i
  obtain ⟨h, k, l⟩ := (mem_pairs x).mp hx
  fin_cases i <;> simp [Fin.rev, h, k, l]

/-- Coordinates of the split middle-block centre. -/
def middleEquiv : middle ≃ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.val 0, x.val 1)
  invFun p := ⟨![p.1, p.2, p.2, -p.1 - 2 * p.2], (mem_middle _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h, k⟩ := (mem_middle _).mp x.property
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h
    · exact k.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinates of the folded middle-block centre. -/
def fixedMiddleEquiv : ↥(middle ⊓ fixed) ≃ₗ[ℝ] ℝ where
  toFun x := x.val 0
  invFun t := ⟨![t, 0, 0, -t], (mem_fixed_middle _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h, k, l⟩ := (mem_fixed_middle _).mp x.property
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact h.symm
    · exact k.symm
    · exact l.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinates of the `(2,2)` block centre. -/
def pairsEquiv : pairs ≃ₗ[ℝ] ℝ where
  toFun x := x.val 0
  invFun t := ⟨![t,t,-t,-t], (mem_pairs _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h, k, l⟩ := (mem_pairs _).mp x.property
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact h.symm
    · exact k.symm
    · exact l.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ranks : Module.finrank ℝ middle = 2 ∧ Module.finrank ℝ pairs = 1 ∧
    Module.finrank ℝ ↥(middle ⊓ fixed) = 1 ∧ Module.finrank ℝ ↥(pairs ⊓ fixed) = 1 := by
  rw [pairs_fixed, middleEquiv.finrank_eq, pairsEquiv.finrank_eq, fixedMiddleEquiv.finrank_eq]
  simp [Module.finrank_prod]

/-- Inclusion of one centre into a Weyl translate of another in diagonal coordinates. -/
def embeds (A B : Submodule ℝ Diagonal) : Prop :=
  ∃ w : Equiv.Perm (Fin 4), ∀ x ∈ A, x ∘ w ∈ B

theorem split_embedding : embeds pairs middle := by
  refine ⟨Equiv.swap 0 2, fun x hx => (mem_middle _).mpr ?_⟩
  obtain ⟨h, k, l⟩ := (mem_pairs x).mp hx
  change x 1 = x 0 ∧ x 3 = -x 2 - 2 * x 1
  exact ⟨h, by linarith⟩

theorem no_fixed_embedding : ¬ embeds (pairs ⊓ fixed) (middle ⊓ fixed) := by
  rw [pairs_fixed]
  rintro ⟨w, hw⟩
  let x : Diagonal := ![1, 1, -1, -1]
  have hn : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> norm_num [x]
  exact hn (w 1) ((mem_fixed_middle _).mp (hw x ((mem_pairs _).mpr ⟨rfl, rfl, rfl⟩))).1

end Langlands.Stabilization.Geometric.UnitaryFourLevis
