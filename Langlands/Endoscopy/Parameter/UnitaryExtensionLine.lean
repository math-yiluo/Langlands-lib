import Langlands.Endoscopy.Parameter.UnitaryExtension
import Langlands.Endoscopy.Parameter.ParityExamples
import Mathlib.Data.ZMod.Basic

/-! # The negative twist on a line for the cyclic group of order four -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.UnitaryExtension.CyclicFour

open Matrix

/-- Write the additive residue classes multiplicatively. -/
abbrev W := Multiplicative (ZMod 4)

/-- The class of one generates the cyclic group. -/
def c : W := Multiplicative.ofAdd 1

/-- The two even residues. -/
def H : Subgroup W where
  carrier := {w | w = 1 ∨ w = c ^ 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    change ∀ ⦃x y : W⦄, (x = 1 ∨ x = c ^ 2) → (y = 1 ∨ y = c ^ 2) →
      (x * y = 1 ∨ x * y = c ^ 2)
    decide
  inv_mem' := by
    change ∀ ⦃x : W⦄, (x = 1 ∨ x = c ^ 2) → (x⁻¹ = 1 ∨ x⁻¹ = c ^ 2)
    decide

/-- The generator of order four as outside lift. -/
def lift : Lift H where
  index := by
    apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    refine ⟨c, ?_, ?_⟩
    · change ¬ (c = 1 ∨ c = c ^ 2)
      decide
    · change ∀ w : W, (w * c = 1 ∨ w * c = c ^ 2) ∨ (w = 1 ∨ w = c ^ 2)
      decide
  c := c
  outside := by
    change ¬ (c = 1 ∨ c = c ^ 2)
    decide

private theorem cases_H (h : H) : h = 1 ∨ h = lift.data.d :=
  Or.imp Subtype.ext Subtype.ext (show h.val = 1 ∨ h.val = c ^ 2 from h.property)

private theorem square_ne : lift.data.d ≠ 1 := by
  intro h
  exact (by decide : c ^ 2 ≠ 1) (congrArg Subtype.val h)

/-- The character taking the nonidentity element to `-1`. -/
def chi : H →* ℂˣ where
  toFun h := if h = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have hd : lift.data.d * lift.data.d = 1 := Subtype.ext (by change c ^ 2 * c ^ 2 = 1; decide)
    rcases cases_H x with rfl | rfl <;> rcases cases_H y with rfl | rfl <;>
      simp [hd, square_ne]

theorem chi_conj (h : H) : chi (lift.data.c h) = (chi h)⁻¹ := by
  rcases cases_H h with rfl | rfl
  · simp
  · rw [lift.data.fixed]
    simp [chi, square_ne]

theorem chi_square : (chi lift.data.d : ℂ) = -1 := by simp [chi, square_ne]

/-- The section `w ↦ (1,w)`. -/
def trivialSection : Section H lift.index 1 where
  hom := SemidirectProduct.inr
  proj _ := rfl

/-- The trivial line extends, and its negative twist has the opposite matrix parity and
is outside the ordinary restriction image. -/
def LineStatement : Prop :=
  trivialSection.restrict = 1 ∧
  Relations lift (1 : H →* GL (Fin 1) ℂ) 1 ∧
  ForUnitary lift.data 1 trivialSection.restrict ∧
  HasMatrixParity lift.data trivialSection.restrict 1 ∧
  characterTwist trivialSection.restrict chi = lineRepresentation chi ∧
  HasMatrixParity lift.data (lineRepresentation chi) (-1) ∧
  ¬ Extendible lift.index (lineRepresentation chi)

example (r : ReconstructionStatement.{0}) (w : W) :
    (trivialSection.hom w).left = reconstruct lift trivialSection.restrict 1 w :=
  (r W H lift 1 (by decide)).2 trivialSection w

example (g : GramStatement.{0}) : Relations lift (1 : H →* GL (Fin 1) ℂ) 1 := by
  apply (g W H lift 1 (by decide) 1 1).2
  simp
  ext i j
  rw [Subsingleton.elim i j]
  rfl

example (e : ExtensionStatement.{0}) :
    Extendible lift.index trivialSection.restrict ↔
      HasMatrixParity lift.data trivialSection.restrict 1 := by
  simpa using (e W H lift 1 (by decide) trivialSection.restrict).1

example (t : TwistedImageStatement.{0}) :
    (∃ s : Section H lift.index 1, characterTwist s.restrict chi = lineRepresentation chi) ↔
      HasMatrixParity lift.data (lineRepresentation chi) (-1) := by
  simpa using (t W H lift 1 (by decide) chi (-1) (Or.inr rfl) chi_conj chi_square
    (lineRepresentation chi)).1

end Langlands.Endoscopy.Parameter.UnitaryExtension.CyclicFour
