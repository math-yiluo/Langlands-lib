import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagBlocks

/-! # Centralizers of block diagonal Lie algebras -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SelfDualBlocks
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {N : ℕ} {K : Type*} [RCLike K]
local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- A matrix commutes with a diagonal exactly when its support respects the fibers. -/
theorem diagonal_commute_iff (d : Fin N → K) (Y : Mat) :
    Commute (Matrix.diagonal d) Y ↔ ∀ i j, Y i j ≠ 0 → d i = d j := by
  constructor
  · intro h i j hij
    have he := congrArg (fun A : Mat => A i j) h.eq
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Y i j)] at he
    exact mul_right_cancel₀ hij he
  · intro h
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : Y i j = 0
    · rw [he, mul_zero, zero_mul]
    · rw [h _ _ he, mul_comm]

variable [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}

namespace FlagPair

variable (P : FlagPair R lab)

/-- Every split direction acts by scalars on the label spaces. -/
def HasScalarSplit (P : FlagPair R lab) : Prop := ∀ X ∈ P.pair.splitPart,
  Matrix.IsDiag X ∧ ∀ i j, lab i = lab j → X i i = X j j

theorem mem_levi_iff_of_scalar (hs : P.HasScalarSplit) (g : G) :
    g ∈ P.pair.leviSubgroup ↔ IsBlockDiagonal lab (R.toUnits g).val := by
  refine ⟨P.block_of_mem_levi, fun hg => ?_⟩
  rw [← P.pair.toUnits_mem_leviUnits_iff, P.pair.mem_leviUnits]
  refine ⟨⟨g,rfl⟩, fun X hx => ?_⟩
  obtain ⟨hd, he⟩ := hs X hx
  apply Commute.symm
  rw [← hd.diagonal_diag, diagonal_commute_iff]
  exact fun i j hij => he i j (not_ne_iff.mp fun h => hij (hg _ _ h))

theorem mem_levi_iff_shape (hs : P.HasScalarSplit) (hl : Monotone lab) (g : G) :
    g ∈ P.pair.leviSubgroup ↔ R.toUnits g ∈ (shape lab).leviSubgroup K := by
  rw [P.mem_levi_iff_of_scalar hs, mem_leviSubgroup_iff K hl]

theorem split_eq_of_entry {X : Mat} (hx : X ∈ P.pair.splitPart) (hd : X.IsDiag)
    {Y : Mat} (hy : Y ∈ R.lieAlgebra) (hb : IsBlockDiagonal lab Y)
    {i j : Fin N} (h : Y i j ≠ 0) : X i i = X j j := by
  have hc := (P.mem_split_iff.mp hx).2.2 Y hy hb
  rw [← hd.diagonal_diag, diagonal_commute_iff] at hc
  exact hc i j h

theorem split_zero_of_diagonal {X : Mat} (hx : X ∈ P.pair.splitPart) {d : Fin N → K}
    (hy : Matrix.diagonal d ∈ R.lieAlgebra) {i j : Fin N} (hne : d i ≠ d j) : X i j = 0 := by
  have hb : IsBlockDiagonal lab (Matrix.diagonal d) := fun _ _ h =>
    Matrix.diagonal_apply_ne _ (fun e => h (congrArg lab e))
  have hc := ((P.mem_split_iff.mp hx).2.2 _ hy hb).symm
  by_contra h
  exact hne ((diagonal_commute_iff _ _).mp hc i j h)

theorem scalar_of_full_lie (hall : ∀ X, X ∈ R.lieAlgebra) : P.HasScalarSplit := by
  intro X hx
  have hd : X.IsDiag := by
    intro i j hij
    exact P.split_zero_of_diagonal hx (d := fun k => if i = k then 1 else 0) (hall _)
      (by simp [hij])
  refine ⟨hd, fun i j hij => P.split_eq_of_entry hx hd (hall (Matrix.single i j 1)) ?_ ?_⟩
  · intro r s h
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact h hij
  · rw [Matrix.single_apply_same]
    exact one_ne_zero

theorem scalar_linear {R : RealReductiveGroup Mat (GeneralLinear N K)}
    (P : FlagPair R lab) (hu : R.toUnits = MonoidHom.id _) : P.HasScalarSplit := by
  apply P.scalar_of_full_lie
  intro X
  rw [RealReductiveGroup.mem_lieAlgebra]
  intro t
  rw [hu]
  exact ⟨expUnit Mat (t • X), rfl⟩

end FlagPair

namespace FormLie

variable (F : FormLie R) (P : FlagPair R lab)

/-- The fixed axes, when distinct, carry the positive definite real plane. -/
def FixedAxes (F : FormLie R) : Prop := ∀ i j, i ≠ j → F.p i = i → F.p j = j →
  ∀ a : K, F.σ (star a) * (F.c j : K) = (F.c i : K) * a

/-- Conditions on the signs of a symmetric, alternating or unitary model. -/
def Signs (F : FormLie R) : Prop := Function.Involutive F.σ ∧
  (∀ i, F.σ (F.c i : K) = F.c i) ∧ ∀ i j,
    (F.c (F.p i) : K) * F.c j = (F.c (F.p j) : K) * F.c i

private def difference (i k : Fin N) : ℝ :=
  (if k = i then 1 else 0) - (if F.p k = i then 1 else 0)

private theorem difference_opp (i k : Fin N) : F.difference i (F.p k) = -F.difference i k := by
  rw [difference, difference, F.invol k, neg_sub]

private theorem difference_ne {i j : Fin N} (hi : F.p i ≠ i) (h : i ≠ j) :
    algebraMap ℝ K (F.difference i i) ≠ algebraMap ℝ K (F.difference i j) := by
  apply (algebraMap ℝ K).injective.ne
  by_cases hj : F.p j = i <;> norm_num [difference, hi, hj, Ne.symm h]

theorem split_diagonal (hf : F.FixedAxes) {X : Mat} (hx : X ∈ P.pair.splitPart) : X.IsDiag := by
  intro i j hij
  by_cases hi : F.p i = i
  · by_cases hj : F.p j = j
    · have he := (F.mem X).mp (P.pair.splitPart_le hx) i j
      have hs := P.pair.dagger_eq _ hx
      rw [F.dagger] at hs
      change Xᴴ = X at hs
      have hji : star (X i j) = X j i := congrArg (fun A : Mat => A j i) hs
      rw [hi, hj, ← hji, hf i j hij hi hj, ← two_mul] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero)).resolve_left
        (F.c i).ne_zero
    · exact P.split_zero_of_diagonal hx (d := fun k => algebraMap ℝ K (F.difference j k))
        (F.grading _ (F.difference_opp j)).lie (Ne.symm (F.difference_ne hj (Ne.symm hij)))
  · exact P.split_zero_of_diagonal hx (d := fun k => algebraMap ℝ K (F.difference i k))
      (F.grading _ (F.difference_opp i)).lie (F.difference_ne hi hij)

/-- A matrix unit and the companion entry imposed by the form equation. -/
def paired (i j : Fin N) (a : K) : Mat :=
  Matrix.single i j (a * F.c j) - Matrix.single (F.p j) (F.p i) (F.σ a * F.c i)

theorem paired_mem (hs : F.Signs) (i j : Fin N) (a : K) : F.paired i j a ∈ R.lieAlgebra := by
  rw [F.mem]
  intro r s
  have hp (x y : Fin N) : x = F.p y ↔ F.p x = y :=
    ⟨fun h => by rw [h, F.invol y], fun h => by rw [← h, F.invol x]⟩
  simp only [paired, Matrix.sub_apply, Matrix.single, Matrix.of_apply, F.p.injective.eq_iff,
    hp i s, hp j r]
  by_cases h : i = r ∧ j = s
  · rcases h with ⟨rfl,rfl⟩
    by_cases e : F.p j = i ∧ F.p i = j
    · have he := hs.2.2 i j
      rw [e.1, e.2] at he
      simp only [e.1, e.2, and_self, ite_true, map_sub, map_mul, hs.2.1, hs.1 a]
      linear_combination F.σ a * he
    · simp only [and_comm (a := F.p i = j), e, ite_false, and_self, ite_true,
        zero_sub, sub_zero, map_neg, map_mul, hs.1 a, hs.2.1]
      ring
  · by_cases e : F.p j = r ∧ F.p i = s
    · rw [ite_eq_left e, ite_eq_right h, ite_eq_left (And.symm e), ite_eq_right (mt And.symm h)]
      simp only [sub_zero, zero_sub, map_mul, hs.2.1]
      rw [← e.1, ← e.2]
      linear_combination F.σ a * hs.2.2 i j
    · simp only [ite_eq_right h, ite_eq_right e, ite_eq_right (mt And.symm e),
        ite_eq_right (mt And.symm h), sub_zero, map_zero, zero_mul, mul_zero, add_zero]

theorem paired_block (hl : ∀ i, lab (F.p i) = -lab i) {i j : Fin N} (hij : lab i = lab j)
    (a : K) : IsBlockDiagonal lab (F.paired i j a) := by
  intro r s h
  rw [paired, Matrix.sub_apply, Matrix.single_apply_of_ne, Matrix.single_apply_of_ne, sub_zero]
  · rintro ⟨rfl, rfl⟩
    exact h (by rw [hl, hl, hij])
  · rintro ⟨rfl, rfl⟩
    exact h hij

theorem split_entry_eq (hs : F.Signs) (hl : ∀ i, lab (F.p i) = -lab i)
    {X : Mat} (hx : X ∈ P.pair.splitPart) (hd : X.IsDiag)
    {i j : Fin N} (hij : lab i = lab j) (hne : F.p j ≠ i) : X i i = X j j := by
  apply P.split_eq_of_entry hx hd (F.paired_mem hs i j 1) (F.paired_block hl hij 1)
  rw [paired, Matrix.sub_apply, Matrix.single_apply_same, Matrix.single_apply_of_row_ne hne,
    sub_zero, one_mul]
  exact (F.c j).ne_zero

/-- A zero label space with only one hyperbolic pair needs an extra test. -/
def PlaneTest (F : FormLie R) (lab : Fin N → ℤ) : Prop := ∀ i j, i ≠ j → F.p j = i →
  lab i = 0 → (∀ k, lab k = 0 → k = i ∨ k = j) → ∃ a : K, a * F.c j ≠ F.σ a * F.c i

theorem scalar (hf : F.FixedAxes) (hs : F.Signs) (hl : ∀ i, lab (F.p i) = -lab i)
    (ht : F.PlaneTest lab) : P.HasScalarSplit := by
  intro X hx
  have hd := F.split_diagonal P hf hx
  refine ⟨hd, fun i j hij => ?_⟩
  by_cases he : i = j
  · rw [he]
  by_cases hp : F.p j = i
  · have hi : lab i = 0 := by have := hl j; rw [hp] at this; omega
    by_cases h : ∀ k, lab k = 0 → k = i ∨ k = j
    · obtain ⟨a, ha⟩ := ht i j he hp hi h
      apply P.split_eq_of_entry hx hd (F.paired_mem hs i j a) (F.paired_block hl hij a)
      have hp' : F.p i = j := by rw [← hp, F.invol j]
      rw [paired, Matrix.sub_apply, hp, hp', Matrix.single_apply_same, Matrix.single_apply_same]
      exact sub_ne_zero.mpr ha
    · push Not at h
      obtain ⟨k,hk,hki,hkj⟩ := h
      exact (F.split_entry_eq P hs hl hx hd (hi.trans hk.symm)
        (fun e => hkj (F.p.injective (e.trans hp.symm)))).trans
        (F.split_entry_eq P hs hl hx hd (hk.trans (hi.symm.trans hij)) (by rw [hp]; exact Ne.symm hki))
  · exact F.split_entry_eq P hs hl hx hd hij hp

end FormLie
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
