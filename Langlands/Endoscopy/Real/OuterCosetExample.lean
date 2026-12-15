import Langlands.Endoscopy.Real.OuterCosetStatement
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # Two signs and a nontrivial kernel -/

noncomputable section

namespace Langlands.Endoscopy.Real.OuterCosetExample

/-- Projection of the four-group to its second sign. -/
def q : ℤˣ × ℤˣ →* ℤˣ := MonoidHom.snd _ _

/-- The usual inclusion of the signs into the complex units. -/
def sign : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

/-- The first sign on the kernel. -/
def η : q.ker →* ℂˣ := (sign.comp (MonoidHom.fst _ _)).comp q.ker.subtype

/-- The extension trivial on the second factor. -/
def first : ComponentExtension q η := ⟨sign.comp (MonoidHom.fst _ _), rfl⟩

/-- The product of the two signs. -/
def both : ComponentExtension q η := first.twist sign

/-- An element of the nonidentity coset. -/
def outer : ℤˣ × ℤˣ := (1, -1)

/-- Use the trivial action on another copy of the sign group. -/
def action : ℤˣ →* MulAut ℤˣ := 1

/-- Restrict to the second factor and inflate to the semidirect product. -/
def matching (ρ : ComponentExtension q η) :
    SemidirectExtension action (Representation.trivial ℂ ℤˣ ℂ) :=
  ⟨characterRepresentation ((ρ.val.comp (MonoidHom.inr _ _)).comp SemidirectProduct.rightHom), by
    apply MonoidHom.ext
    intro g
    change (ρ.val 1 : ℂ) • (1 : Module.End ℂ ℂ) = 1
    rw [map_one, Units.val_one, one_smul]⟩

private theorem matching_equivariant : IsEquivariantMatching matching := by
  intro ρ χ
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change ((χ x.right * ρ.val (1, x.right) : ℂˣ) : ℂ) • (1 : Module.End ℂ ℂ) =
    (χ x.right : ℂ) • (ρ.val (1, x.right) : ℂ) • (1 : Module.End ℂ ℂ)
  rw [Units.val_mul, smul_smul]

private theorem onto : Function.Surjective q := fun a => ⟨(1, a), rfl⟩

private theorem card : Nat.card ℤˣ = 2 := by simp [Nat.card_eq_fintype_card]

example : Nontrivial q.ker := by
  refine ⟨⟨⟨(-1, 1), rfl⟩, 1, ?_⟩⟩
  intro h
  have h' : (-1 : ℤˣ) = 1 := congrArg (fun k : q.ker => k.val.1) h
  exact (by decide : (-1 : ℤˣ) ≠ 1) h'

example : (first.val outer : ℂ) = 1 ∧ (both.val outer : ℂ) = -1 := by
  change ((1 : ℤ) : ℂ) = 1 ∧ ((-1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) = -1
  simp

example : (η ⟨(-1, 1), rfl⟩ : ℂ) = -1 := by
  change ((-1 : ℤ) : ℂ) = -1
  simp

example : (matching first).val ⟨1, -1⟩ 1 = 1 ∧ (matching both).val ⟨1, -1⟩ 1 = -1 := by
  change ((1 : ℤ) : ℂ) * 1 = 1 ∧ ((-1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) * 1 = -1
  simp

example (h : ComponentCharacterExtensionStatement.{0, 0}) :
    ∃! χ : ℤˣ →* ℂˣ, first.twist χ = both :=
  (h q onto card η).2 first both

example (h : OuterCosetTwistStatement.{0, 0, 0, 0}) :
    SameCosetEvaluations first both (matching first) ((matching first).twist sign) outer :=
  h first (matching first) sign outer

example (h : OuterCosetIndependenceStatement.{0, 0, 0, 0}) :
    SameCosetEvaluations first both (matching first) (matching both) outer :=
  ((h onto card matching matching_equivariant).2 first both).2 outer

end Langlands.Endoscopy.Real.OuterCosetExample
