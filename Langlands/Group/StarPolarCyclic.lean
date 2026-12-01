import Langlands.Group.ClosedOrbit
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Compact cyclic vectors in Kronecker tests of star-closed polar matrix groups -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix
open Langlands.Group.ClosedOrbit (kroneckerPower kroneckerPower_one kroneckerPower_mul
  conjTranspose_kroneckerPower)

namespace Langlands.Group.StarPolarCyclic

section Tests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex matrix next to its entrywise complex conjugate, as a block-diagonal matrix. -/
def doubled (X : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks X 0 0 (X.map (starRingEnd ℂ))

theorem doubled_one : doubled (1 : Matrix ι ι ℂ) = 1 := by
  simp [doubled, fromBlocks_one]

theorem doubled_mul (X Y : Matrix ι ι ℂ) : doubled (X * Y) = doubled X * doubled Y := by
  simp [doubled, fromBlocks_multiply, Matrix.map_mul]

theorem doubled_conjTranspose (X : Matrix ι ι ℂ) : doubled Xᴴ = (doubled X)ᴴ := by
  simp only [doubled, fromBlocks_conjTranspose, conjTranspose_zero]
  congr 1

/-- The `d`th Kronecker power of `doubled X`, on words of length `d` in `ι ⊕ ι`. -/
def testMatrix (d : ℕ) (X : Matrix ι ι ℂ) :
    Matrix (Fin d → ι ⊕ ι) (Fin d → ι ⊕ ι) ℂ :=
  kroneckerPower d (doubled X)

theorem testMatrix_one (d : ℕ) : testMatrix d (1 : Matrix ι ι ℂ) = 1 := by
  rw [testMatrix, doubled_one, kroneckerPower_one]

theorem testMatrix_mul (d : ℕ) (X Y : Matrix ι ι ℂ) :
    testMatrix d (X * Y) = testMatrix d X * testMatrix d Y := by
  rw [testMatrix, doubled_mul, kroneckerPower_mul]
  rfl

theorem testMatrix_conjTranspose (d : ℕ) (X : Matrix ι ι ℂ) :
    testMatrix d Xᴴ = (testMatrix d X)ᴴ := by
  rw [testMatrix, testMatrix, doubled_conjTranspose, conjTranspose_kroneckerPower]

theorem testMatrix_apply (d : ℕ) (X : Matrix ι ι ℂ) (I J : Fin d → ι ⊕ ι) :
    testMatrix d X I J = ∏ t, doubled X (I t) (J t) :=
  rfl

/-- The Kronecker test operator on the Euclidean space of words. -/
def testOp (d : ℕ) (X : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (Fin d → ι ⊕ ι) →L[ℂ] EuclideanSpace ℂ (Fin d → ι ⊕ ι) :=
  Matrix.toEuclideanCLM (n := Fin d → ι ⊕ ι) (𝕜 := ℂ) (testMatrix d X)

theorem testOp_apply (d : ℕ) (X : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (Fin d → ι ⊕ ι))
    (I : Fin d → ι ⊕ ι) : testOp d X v I = ∑ J, testMatrix d X I J * v J :=
  rfl

theorem testOp_one (d : ℕ) : testOp d (1 : Matrix ι ι ℂ) = 1 := by
  rw [testOp, testMatrix_one, map_one]

theorem testOp_mul (d : ℕ) (X Y : Matrix ι ι ℂ) :
    testOp d (X * Y) = testOp d X * testOp d Y := by
  rw [testOp, testMatrix_mul, map_mul]
  rfl

theorem testOp_conjTranspose (d : ℕ) (X : Matrix ι ι ℂ) :
    testOp d Xᴴ = (testOp d X).adjoint := by
  rw [testOp, testMatrix_conjTranspose, ← star_eq_conjTranspose, map_star]
  rfl

end Tests

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a letter of `ι ⊕ ι`. -/
def letterWeight (w : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim w w

/-- The weight of a word: the product of the weights of its letters. -/
def wordWeight (w : ι → ℝ) {d : ℕ} (I : Fin d → ι ⊕ ι) : ℝ := ∏ t, letterWeight w (I t)

theorem letterWeight_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (a : ι ⊕ ι) :
    0 < letterWeight w a := by
  cases a <;> exact hw _

theorem wordWeight_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) {d : ℕ} (I : Fin d → ι ⊕ ι) :
    0 < wordWeight w I :=
  Finset.prod_pos fun t _ => letterWeight_pos hw (I t)

theorem doubled_diagonal (w : ι → ℝ) :
    doubled (diagonal fun i => (w i : ℂ)) =
      diagonal fun a => (letterWeight w a : ℂ) := by
  ext a b
  cases a <;> cases b <;>
    simp [doubled, letterWeight, diagonal_apply]

theorem testMatrix_diagonal (d : ℕ) (w : ι → ℝ) :
    testMatrix d (diagonal fun i => (w i : ℂ)) =
      diagonal fun I : Fin d → ι ⊕ ι => (wordWeight w I : ℂ) := by
  ext I J
  rw [testMatrix_apply, doubled_diagonal]
  by_cases h : I = J
  · subst h
    simp [wordWeight]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (diagonal_apply_ne _ ht)

/-- `M` is unitriangular for the weight `f`: an entry vanishes when its row is lighter than its
column, and between indices of equal weight `M` agrees with the identity matrix. -/
def IsWeightUnitriangular {κ : Type*} [DecidableEq κ] (f : κ → ℝ) (M : Matrix κ κ ℂ) : Prop :=
  ∀ i j, (f i < f j → M i j = 0) ∧ (f i = f j → M i j = (1 : Matrix κ κ ℂ) i j)

theorem doubled_isWeightUnitriangular {w : ι → ℝ} {n : Matrix ι ι ℂ}
    (hn : IsWeightUnitriangular w n) : IsWeightUnitriangular (letterWeight w) (doubled n) := by
  intro a b
  rcases a with i | i <;> rcases b with j | j
  · simpa [doubled, letterWeight, one_apply] using hn i j
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [one_apply_ne (by simp)]
    rfl
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [one_apply_ne (by simp)]
    rfl
  · obtain ⟨h1, h2⟩ := hn i j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [doubled, h1 h]
    · simp only [doubled, letterWeight, Sum.elim_inr] at h ⊢
      rw [fromBlocks_apply₂₂, map_apply, h2 h]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [one_apply_ne hij, one_apply_ne (by simpa using hij), map_zero]

theorem testMatrix_isWeightUnitriangular {w : ι → ℝ} (hw : ∀ i, 0 < w i) {n : Matrix ι ι ℂ}
    (hn : IsWeightUnitriangular w n) (d : ℕ) :
    IsWeightUnitriangular (fun I : Fin d → ι ⊕ ι => wordWeight w I) (testMatrix d n) := by
  have hdn := doubled_isWeightUnitriangular hn
  have hle (I J : Fin d → ι ⊕ ι) (h : testMatrix d n I J ≠ 0) (t : Fin d) :
      letterWeight w (J t) ≤ letterWeight w (I t) := by
    by_contra hlt
    exact h (Finset.prod_eq_zero (Finset.mem_univ t) ((hdn _ _).1 (lt_of_not_ge hlt)))
  have hmono (I J : Fin d → ι ⊕ ι) (h : testMatrix d n I J ≠ 0) : wordWeight w J ≤ wordWeight w I :=
    Finset.prod_le_prod₀ (fun t _ => (letterWeight_pos hw _).le) (fun t _ => hle I J h t)
  intro I J
  constructor
  · intro hlt
    by_contra h
    exact absurd (hmono I J h) (not_le.mpr hlt)
  · intro heq
    by_cases hIJ : I = J
    · subst hIJ
      rw [testMatrix_apply, one_apply_eq]
      exact Finset.prod_eq_one fun t _ => by rw [(hdn _ _).2 rfl, one_apply_eq]
    · rw [one_apply_ne hIJ]
      by_contra h
      have hall : ∀ t, letterWeight w (J t) = letterWeight w (I t) := by
        by_contra hex
        push Not at hex
        obtain ⟨t, ht⟩ := hex
        have hlt : wordWeight w J < wordWeight w I :=
          Finset.prod_lt_prod₀ (fun t _ => letterWeight_pos hw _) (fun t _ => hle I J h t)
            ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hle I J h t) ht⟩
        exact (ne_of_gt hlt) heq
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hIJ
      apply h
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      rw [(hdn _ _).2 (hall t).symm, one_apply_ne ht]

/-- A matrix commuting with a real diagonal matrix has no entries between different weights. -/
theorem apply_eq_zero_of_commute_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ℝ}
    {M : Matrix κ κ ℂ}
    (h : M * diagonal (fun I => (f I : ℂ)) = diagonal (fun I => (f I : ℂ)) * M) {I J : κ}
    (hIJ : f I ≠ f J) : M I J = 0 := by
  have hc := congrFun (congrFun h I) J
  rw [mul_diagonal, diagonal_mul] at hc
  have h0 : M I J * ((f J : ℂ) - f I) = 0 := by
    rw [mul_sub, hc, mul_comm, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact h1
  · exact absurd (by exact_mod_cast (sub_eq_zero.mp h1).symm) hIJ

end Weights

section TopPiece

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "V" => EuclideanSpace ℂ κ

local notation "toCLM" => Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)

theorem toEuclideanCLM_coord (M : Matrix κ κ ℂ) (v : V) (I : κ) :
    toCLM M v I = ∑ J, M I J * v J :=
  rfl

theorem toEuclideanCLM_diagonal_coord (f : κ → ℂ) (v : V) (I : κ) :
    toCLM (diagonal f) v I = f I * v I := by
  rw [toEuclideanCLM_coord, Finset.sum_eq_single I]
  · rw [diagonal_apply_eq]
  · intro J _ hJ
    rw [diagonal_apply_ne _ (Ne.symm hJ), zero_mul]
  · simp

/-- A subspace stable under a real diagonal operator is stable under every polynomial in it of the
form `∏ (D - a)`. -/
theorem prod_sub_mem (f : κ → ℝ) (W : Submodule ℂ V)
    (hW : ∀ w ∈ W, toCLM (diagonal fun I => (f I : ℂ)) w ∈ W)
    (s : Finset ℝ) {w : V} (hw : w ∈ W) :
    toCLM (diagonal fun I => ∏ a ∈ s, ((f I : ℂ) - a)) w ∈ W := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (diagonal fun I : κ => ∏ a ∈ (∅ : Finset ℝ), ((f I : ℂ) - a)) = 1 := by
      simp [diagonal_one]
    rw [h1, map_one]
    exact hw
  | insert a s ha ih =>
    let u := toCLM (diagonal fun I => ∏ b ∈ s, ((f I : ℂ) - b)) w
    have hcoord : toCLM (diagonal fun I => ∏ b ∈ insert a s, ((f I : ℂ) - b)) w =
        toCLM (diagonal fun I => (f I : ℂ)) u - (a : ℂ) • u := by
      ext I
      simp only [u, toEuclideanCLM_diagonal_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.prod_insert ha]
      ring
    rw [hcoord]
    exact W.sub_mem (hW u ih) (W.smul_mem _ ih)

/-- A nonzero subspace stable under a real diagonal operator has a heaviest weight `μ`, and contains
a nonzero vector supported on the coordinates of weight `μ`. -/
theorem exists_top_weight (f : κ → ℝ) (W : Submodule ℂ V) (hW0 : W ≠ ⊥)
    (hW : ∀ w ∈ W, toCLM (diagonal fun I => (f I : ℂ)) w ∈ W) :
    ∃ μ : ℝ, (∀ w ∈ W, ∀ I, w I ≠ 0 → f I ≤ μ) ∧
      ∃ w ∈ W, w ≠ 0 ∧ ∀ I, f I ≠ μ → w I = 0 := by
  classical
  let s : Finset κ := Finset.univ.filter fun I => ∃ w ∈ W, w I ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    obtain ⟨I, hI⟩ : ∃ I, w I ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (PiLp.ext h)
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hI⟩⟩
  obtain ⟨I0, hI0s, hmax⟩ := s.exists_max_image f hs
  obtain ⟨w, hw, hwI0⟩ := (Finset.mem_filter.mp hI0s).2
  refine ⟨f I0, fun w hw I hI => hmax I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hI⟩), ?_⟩
  let t : Finset ℝ := (Finset.univ.image f).erase (f I0)
  let u := toCLM (diagonal fun I => ∏ a ∈ t, ((f I : ℂ) - a)) w
  refine ⟨u, prod_sub_mem f W hW t hw, ?_, ?_⟩
  · intro hu
    have hI0 := congrArg (fun v : V => v I0) hu
    simp only [u, toEuclideanCLM_diagonal_coord, PiLp.zero_apply] at hI0
    rcases mul_eq_zero.mp hI0 with h | h
    · obtain ⟨a, ha, hfa⟩ := Finset.prod_eq_zero_iff.mp h
      exact (Finset.ne_of_mem_erase ha) (by exact_mod_cast (sub_eq_zero.mp hfa).symm)
    · exact hwI0 h
  · intro I hI
    simp only [u, toEuclideanCLM_diagonal_coord]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (s := t)
      (f := fun a : ℝ => ((f I : ℂ) - (a : ℂ))) (Finset.mem_erase.mpr ⟨hI, Finset.mem_image_of_mem f (Finset.mem_univ I)⟩) (sub_self _)) _

/-- A weight-unitriangular operator stabilizing `W` fixes every vector of `W` supported on the
heaviest weight of `W`. -/
theorem unitriangular_fixes_top (f : κ → ℝ) {M : Matrix κ κ ℂ} (hM : IsWeightUnitriangular f M)
    (W : Submodule ℂ V) (hMW : ∀ w ∈ W, toCLM M w ∈ W) (μ : ℝ)
    (hμ : ∀ w ∈ W, ∀ I, w I ≠ 0 → f I ≤ μ) {v : V} (hv : v ∈ W)
    (hvμ : ∀ I, f I ≠ μ → v I = 0) : toCLM M v = v := by
  have hu : toCLM M v - v ∈ W := W.sub_mem (hMW v hv) hv
  rw [← sub_eq_zero]
  ext I
  rw [PiLp.zero_apply]
  by_contra hne
  have hle := hμ _ hu I hne
  apply hne
  rw [PiLp.sub_apply, toEuclideanCLM_coord]
  rcases hle.lt_or_eq with hlt | heq
  · rw [Finset.sum_eq_zero, hvμ I hlt.ne, sub_zero]
    intro J _
    by_cases hJ : f J = μ
    · rw [(hM I J).1 (hJ ▸ hlt), zero_mul]
    · rw [hvμ J hJ, mul_zero]
  · rw [Finset.sum_eq_single I, (hM I I).2 rfl, one_apply_eq, one_mul, sub_self]
    · intro J _ hJI
      by_cases hJ : f J = μ
      · rw [(hM I J).2 (heq.trans hJ.symm), one_apply_ne (Ne.symm hJI), zero_mul]
      · rw [hvμ J hJ, mul_zero]
    · simp

/-- An operator commuting with the diagonal weight operator preserves the vectors supported on a
single weight. -/
theorem commute_preserves_weight (f : κ → ℝ) {M : Matrix κ κ ℂ}
    (hM : M * diagonal (fun I => (f I : ℂ)) = diagonal (fun I => (f I : ℂ)) * M) (μ : ℝ) {v : V}
    (hv : ∀ I, f I ≠ μ → v I = 0) (I : κ) (hI : f I ≠ μ) : toCLM M v I = 0 := by
  rw [toEuclideanCLM_coord]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases hJ : f J = μ
  · rw [apply_eq_zero_of_commute_diagonal hM (fun h => hI (h.trans hJ)), zero_mul]
  · rw [hv J hJ, mul_zero]

end TopPiece

end Langlands.Group.StarPolarCyclic
