import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedParameters

/-! # The pinned action on the general linear coordinates of a dual Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.PinnedBlocks

open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter
open ArchimedeanGLFactor ClassicalTits EvenOrthogonal ComplexClassical
open scoped _root_.Matrix Classical

variable {n m : ℕ} {c : Cuts n} {d : Cuts m} (B : BlockMap c d)

/-- Central matrix of the simultaneous imaginary twists evaluated at a Weil norm. -/
def power (d : Cuts m) (t : d.ends → ℝ) (r : ℝˣ) : d.Blocks ℂ := fun i =>
  Units.map (Matrix.scalar (Fin (d.width i)) : ℂ →+* _).toMonoidHom
    (Units.mk0 (((r : ℝ) : ℂ) ^ ((t i : ℂ) * Complex.I))
      (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr r.ne_zero))))

theorem power_val (t : d.ends → ℝ) (r : ℝˣ) (i : d.ends) :
    (power d t r i).val = (((r : ℝ) : ℂ) ^ ((t i : ℂ) * Complex.I)) •
        (1 : Matrix (Fin (d.width i)) (Fin (d.width i)) ℂ) := by
  change Matrix.scalar _ _ = _
  rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rfl

theorem power_mul (t : d.ends → ℝ) (r : ℝˣ) (x : d.Blocks ℂ) (j : d.ends) :
    ((power d t r * x) j).val =
      (((r : ℝ) : ℂ) ^ ((t j : ℂ) * Complex.I)) • (x j).val := by
  rw [Pi.mul_apply, Units.val_mul, power_val, smul_mul_assoc, one_mul]

theorem power_commute (t : d.ends → ℝ) (r : ℝˣ) (x : d.Blocks ℂ) :
    Commute (power d t r) x := by
  change power d t r * x = x * power d t r
  funext i
  apply Units.ext
  rw [power_mul, Pi.mul_apply, Units.val_mul, power_val, mul_smul_comm, mul_one]

/-- The signed block map is the pinned action on dual coordinates over the splitting field.
One change of basis in the target blocks works simultaneously for all Weil elements. -/
def IsPinnedImage {G : Type} (r : G → ℝˣ) (t : d.ends → ℝ)
    (x : G → c.Blocks ℂ) (y : G → d.Blocks ℂ) : Prop :=
  ∃ u : d.Blocks ℂ, ∀ g, y g = power d t (r g) *
    (u * B.act (1 : ℂ ≃ₐ[ℂ] ℂ) (one_mul 1) (x g) * u⁻¹)

theorem unpin_matrix (x : c.Blocks ℂ) (j : d.ends) :
    (((pin B ℂ)⁻¹ * B.act (1 : ℂ ≃ₐ[ℂ] ℂ) (one_mul 1) x * pin B ℂ) j).val =
      if negative B j then ((B.read x j)⁻¹).valᵀ else (B.read x j).val := by
  have hu := complex_unpins B 0 j (B.read x j)
  rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, BlockMap.act, hu,
    ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  cases h : negative B j <;> simp only [complexSigned, h, Bool.false_eq_true, ↓reduceIte] <;> rfl

variable (t : d.ends → ℝ)

theorem real_image {φ : ∀ i, LRep .archimedean RealWeil (c.width i)}
    {φ' : ∀ j, LRep .archimedean RealWeil (d.width j)}
    (h : RealLevi.IsSignedImage (forward B) (widths B) (negative B) t φ φ') :
    IsPinnedImage B RealWeil.norm t (fun g i => (φ i).val g) (fun g j => (φ' j).val g) := by
  refine ⟨(pin B ℂ)⁻¹, fun g => ?_⟩
  rw [inv_inv]
  funext j
  apply Units.ext
  rw [power_mul, unpin_matrix, read_eq]
  have he := permuteBlocks_rel (forward B) (widths B)
    (fun k (f : LRep .archimedean RealWeil k) (u : GL (Fin k) ℂ) => f.val g = u)
    (x := φ) (y := fun i => (φ i).val g) (fun _ => rfl) j
  rw [← he]
  exact h j g

private theorem diagonal_inv (χ : TorusCharacter n) (z : ComplexWeil) :
    ((glParameter χ z)⁻¹).valᵀ = ((glParameter χ z)⁻¹).val := by
  rw [← map_inv, coe_glParameter, Matrix.diagonal_transpose]

theorem complex_image (χ : ∀ i, TorusCharacter (c.width i)) :
    IsPinnedImage B complexNorm t (fun z i => glParameter (χ i) z)
      (fun z j => glParameter (permuteCharacters (forward B) (widths B) (fun _ => false)
        (negative B) t χ j) z) := by
  let f := permuteBlocks (forward B) (widths B) TorusCharacter χ
  choose a ha using fun j => glParameter_signedCharacters (f j) false (negative B j) (t j)
  refine ⟨a * (pin B ℂ)⁻¹, fun z => ?_⟩
  rw [mul_inv_rev, inv_inv, mul_assoc a, ← mul_assoc _ _ a⁻¹, mul_assoc a]
  funext j
  apply Units.ext
  rw [power_mul, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_mul,
    unpin_matrix, read_eq]
  have he := permuteBlocks_rel (forward B) (widths B)
    (fun k (ψ : TorusCharacter k) (u : GL (Fin k) ℂ) => glParameter ψ z = u)
    (x := χ) (y := fun i => glParameter (χ i) z) (fun _ => rfl) j
  rw [← he, diagonal_inv]
  have hh := ha j z
  simp only [Bool.false_eq_true, ↓reduceIte, Units.val_mul] at hh
  cases hs : negative B j <;> simpa only [hs, Bool.false_eq_true, ↓reduceIte, permuteCharacters, f]
    using hh

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.PinnedBlocks
