import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductPermutation
import Langlands.Endoscopy.Classical.TitsBlocks

/-! # The signed block substitution in pinned coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open ArchimedeanGLFactor ClassicalTits EvenOrthogonal Tempered
open Langlands.Shimura.KottwitzDual
open scoped _root_.Matrix Classical

namespace PinnedBlocks

variable {n m : ℕ} {c : Cuts n} {d : Cuts m} (B : BlockMap c d)

/-- The forward permutation for the product transport. -/
def forward : c.ends ≃ d.ends := B.perm.symm

theorem widths : c.width = d.width ∘ forward B := by
  funext i
  obtain ⟨j, rfl⟩ := B.perm.surjective i
  simp only [Function.comp_apply, forward, Equiv.symm_apply_apply, B.size]

def negative (j : d.ends) : Bool := decide (B.sign j ≠ 0)

variable {F : Type} [RCLike F]

/-- Source coordinates, after reindexing, agree with the signed block map's readout. -/
theorem read_eq (x : c.Blocks F) :
    B.read x = permuteBlocks (forward B) (widths B) (fun k => GeneralLinear k F) x := by
  funext j
  have h := permuteBlocks_apply (forward B) (widths B) (fun k => GeneralLinear k F) x (B.perm j)
  have e : forward B (B.perm j) = j := B.perm.symm_apply_apply j
  unfold BlockMap.read
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have hx : HEq (permuteBlocks (forward B) (widths B) (fun k => GeneralLinear k F) x
      (forward B (B.perm j))) (x (B.perm j)) :=
    (heq_of_eq h).trans (cast_heq _ _)
  exact hx.symm.trans (by rw [e])

/-- Signed antidiagonal on each flipped block, in the target labelling. -/
def pin (F : Type) [RCLike F] : d.Blocks F := fun j =>
  if B.sign j = 0 then 1 else signedAntidiagonalUnit (d.width j) F

variable {K : Type} [Field K] [Algebra K F] (σ : F ≃ₐ[K] F) (hσ : σ * σ = 1)

/-- Undo the fixed change of basis in the pinned inverse transpose. -/
def Unpins (D : ∀ j : d.ends, BlockChange F (d.width j)) : Prop :=
  ∀ j g, flipBy (glTwist σ (d.width j) hσ) (B.sign j) g =
    pin B F j * (D j).α g * (pin B F j)⁻¹

private theorem flip_twice (j : d.ends) (g : GeneralLinear (d.width j) F) :
    flipBy (glTwist σ (d.width j) hσ) (B.sign j)
      (flipBy (glTwist σ (d.width j) hσ) (B.sign j) g) = g := by
  by_cases h : B.sign j = 0 <;> simp [flipBy, h]

theorem act_surjective : Function.Surjective (B.act σ hσ) := by
  intro b
  let a : d.Blocks F := fun j => flipBy (glTwist σ (d.width j) hσ) (B.sign j) (b j)
  obtain ⟨x, hx⟩ := (permuteBlocks (forward B) (widths B) (fun k => GeneralLinear k F)).surjective a
  refine ⟨x, ?_⟩
  funext j
  unfold BlockMap.act
  rw [read_eq, hx]
  exact flip_twice B σ hσ j (b j)

theorem Unpins.act {D : ∀ j : d.ends, BlockChange F (d.width j)} (h : Unpins B σ hσ D)
    (x : c.Blocks F) (j : d.ends) :
    (D j).α (B.act σ hσ x j) = (pin B F j)⁻¹ * B.read x j * pin B F j := by
  have he := h j (B.act σ hσ x j)
  unfold BlockMap.act at he
  rw [flip_twice] at he
  exact (show (D j).α (B.act σ hσ x j) = _ from by
    conv_rhs => rw [he]
    simp [mul_assoc, BlockMap.act])

theorem real_unpins (t : d.ends → ℝ) :
    Unpins B (1 : ℝ ≃ₐ[ℝ] ℝ) (one_mul 1)
      (fun j => realSigned (d.width j) (negative B j) (t j)) := by
  intro j g
  by_cases h : B.sign j = 0
  · simp only [flipBy, h, pin, ↓reduceIte, one_mul, inv_one, mul_one, negative, ne_eq,
      not_true_eq_false, decide_false]
    rfl
  · simp only [flipBy, pin, h, ↓reduceIte, negative, ne_eq, not_false_eq_true, decide_true]
    rw [glTwist_apply, BaseChange.entrywiseAut_one_apply]
    rfl

theorem complex_unpins (t : d.ends → ℝ) :
    Unpins B (1 : ℂ ≃ₐ[ℂ] ℂ) (one_mul 1)
      (fun j => complexSigned (d.width j) false (negative B j) (t j)) := by
  intro j g
  by_cases h : B.sign j = 0
  · simp only [flipBy, h, pin, ↓reduceIte, one_mul, inv_one, mul_one, negative, ne_eq,
      not_true_eq_false, decide_false]
    rfl
  · simp only [flipBy, pin, h, ↓reduceIte, negative, ne_eq, not_false_eq_true, decide_true]
    rw [glTwist_apply, BaseChange.entrywiseAut_one_apply]
    rfl

theorem unitary_unpins (hc : Complex.conjAe * Complex.conjAe = 1) (t : d.ends → ℝ) :
    Unpins B Complex.conjAe hc
      (fun j => complexSigned (d.width j) (negative B j) (negative B j) (t j)) := by
  intro j g
  by_cases h : B.sign j = 0
  · simp only [flipBy, h, pin, ↓reduceIte, one_mul, inv_one, mul_one, negative, ne_eq,
      not_true_eq_false, decide_false]
    rfl
  · simp only [flipBy, pin, h, ↓reduceIte, negative, ne_eq, not_false_eq_true, decide_true]
    rw [glTwist_apply]
    rfl

end PinnedBlocks

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
