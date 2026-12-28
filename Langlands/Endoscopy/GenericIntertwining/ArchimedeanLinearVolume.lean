import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMatrixVolume

/-! # General linear and unitary coordinates for the pinned lifts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.MatrixFrame
open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SmoothModel SelfDualBlocks
open Langlands.Shimura.KottwitzDual ClassicalTits
open scoped _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {n : ℕ} {l t : Fin n → ℤ} {p : Equiv.Perm (Fin n)}

/-- Real entry coordinates on the general linear flags. -/
def glRealFrame (l : Fin n → ℤ) : EntryFrame (glRealFlag l).pair (read 1) :=
  (of_linear (glRealFlag l) rfl rfl (d := 1) (fun _ _ => rfl)).frame

/-- Real and imaginary entry coordinates, with the field scale applied at the measure level. -/
def glComplexFrame (l : Fin n → ℤ) : EntryFrame (glComplexFlag l).pair (read 1) :=
  (of_linear (glComplexFlag l) rfl rfl (d := 1) (fun _ _ => rfl)).frame

theorem linear_sq (K : Type) [RCLike K] (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (linearSigns K p i : K) ^ 2 = 1 := by
  simp only [linearSigns, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← pow_mul, mul_comm, pow_mul, neg_sq, one_pow, one_pow]

theorem glReal_moves (h : BasedPermutation l t p) :
    (glRealTitsLift h).MovesEntries (read 1) (read 1) :=
  (balanced_of_signs (d := 1) (fun _ _ => rfl) (linear_sq ℝ p)).moves _ (linearTits_eq ℝ p)

theorem glComplex_moves (h : BasedPermutation l t p) :
    (glComplexTitsLift h).MovesEntries (read 1) (read 1) :=
  (balanced_of_signs (d := 1) (fun _ _ => rfl) (linear_sq ℂ p)).moves _ (linearTits_eq ℂ p)

/-- A singleton of the unitary reflection carries one real parameter. On a pair the
complex trace convention multiplies each real coordinate by the square root of two. -/
def unitaryWeight (i j : Fin n) : ℝˣ :=
  if i = j.rev then 1 else Units.mk0 (Real.sqrt 2) (by positivity)

theorem unitaryWeight_sq (i j : Fin n) :
    (unitaryWeight i j : ℝ) ^ 2 = if i = j.rev then 1 else 2 := by
  by_cases h : i = j.rev <;> simp [unitaryWeight, h, Real.sq_sqrt]

theorem unitaryWeight_symm (i j : Fin n) : unitaryWeight i j = unitaryWeight j i := by
  have h : i = j.rev ↔ j = i.rev := ⟨fun e => by rw [e, Fin.rev_rev],
    fun e => by rw [e, Fin.rev_rev]⟩
  simp only [unitaryWeight, h]

theorem unitary_data (l : Fin n → ℤ) (hl : IsSelfDual l) :
    Data (unitaryFlag l hl).pair unitaryWeight := by
  apply of_form _ (unitary_scalar l hl) (unitaryLie n) _ (Or.inr fun _ => rfl) unitaryWeight_symm
  · intro i j
    change unitaryWeight j.rev i.rev = unitaryWeight i j
    simp only [unitaryWeight, Fin.rev_rev, eq_comm (a := j.rev)]
  · intro i
    change (((-1 : ℂˣ) ^ i.rev.val : ℂˣ) : ℂ) = 1 ∨ (((-1 : ℂˣ) ^ i.rev.val : ℂˣ) : ℂ) = -1
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact neg_one_pow_eq_or ℂ _

def unitaryFrame (l : Fin n → ℤ) (hl : IsSelfDual l) :
    EntryFrame (unitaryFlag l hl).pair (read unitaryWeight) := (unitary_data l hl).frame

theorem unitary_moves (hl : IsSelfDual l) (ht : IsSelfDual t)
    (hr : ∀ i, p i.rev = (p i).rev) (h : BasedPermutation l t p) :
    (unitaryTitsLift hl ht hr h).MovesEntries (read unitaryWeight) (read unitaryWeight) := by
  have hd (i j : Fin n) : unitaryWeight (p i) (p j) = unitaryWeight i j := by
    simp only [unitaryWeight, ← hr, p.injective.eq_iff]
  exact (balanced_of_signs hd (linear_sq ℂ p)).moves _ (linearTits_eq ℂ p)

theorem unitaryStandard_moves {b : SplitBC.Family} {c d : EvenOrthogonal.Cuts n}
    {a : Signed (SplitBC.size b n)} (h : (ClassicalTits.Unitary.level b c).Relative
    (ClassicalTits.Unitary.level b d) a) :
    (unitaryStandardLift h).MovesEntries (read unitaryWeight) (read unitaryWeight) :=
  unitary_moves (SplitBC.cutLabel_isSelfDual c) (SplitBC.cutLabel_isSelfDual d)
    (ClassicalTits.Unitary.relative_rev h)
    ⟨ClassicalTits.Unitary.relative_labels h, ClassicalTits.Unitary.Transporter.relative_order h⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.MatrixFrame
