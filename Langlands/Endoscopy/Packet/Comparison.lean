import Langlands.Endoscopy.Packet.Occurrence

/-! # Comparisons of the finite presentations in AGIKMS §1.5 -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Packet

universe u

/-- Collapsing repeated occurrences gives the quotient by the pair relations.
The same equivalence computes the determinant and the image of `zψ`. -/
def CollapseStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (F : GoodFamily ι),
    F.relations ≤ F.plus ∧
    LinearMap.ker F.collapse = F.relations ∧
    ∃ E : F.Reduced ≃ₗ[ZMod 2] A F.Class,
      (∀ x, E (F.relations.mkQ x) = F.collapse x) ∧
      (∀ x, F.classDet (E (F.relations.mkQ x)) = F.det x) ∧
      E (F.relations.mkQ (z ι)) = F.classParity

/-- For odd total dimension, inclusion on representatives induces an isomorphism. -/
def SpComparisonStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (F : GoodFamily ι), F.det (z ι) = 1 →
    ∃ E : F.Sp ≃ₗ[ZMod 2] F.Full, ∀ x, E x = F.spMap x

/-- In even dimension the connected presentation maps onto precisely the
kernel of the determinant on the full one. The determinant may vanish identically. -/
def EvenComparisonStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] (F : GoodFamily ι) (hz : F.det (z ι) = 0),
    (∃ E : F.SOEven hz ≃ₗ[ZMod 2] LinearMap.ker (F.evenDet hz),
      ∀ x, (E x).val = F.evenMap hz x) ∧
    (Function.Surjective (F.evenDet hz) ↔ ∃ i, Odd (F.dim i))

namespace Examples

/-- Two copies of a single summand of dimension `2n+1`. -/
def twoOdd (n : ℕ) : GoodFamily Bool where
  dim _ := 2 * n + 1
  pos _ := Nat.succ_pos _
  iso := ⊤
  dim_eq _ := rfl

/-- A single summand of dimension `2n+1`. -/
def oneOdd (n : ℕ) : GoodFamily Unit where
  dim _ := 2 * n + 1
  pos _ := Nat.succ_pos _
  iso := ⊤
  dim_eq _ := rfl

example (n : ℕ) : (twoOdd n).collapse (z Bool) = 0 := by
  have h (i : Bool) (c : (twoOdd n).Class) : (twoOdd n).classOf i = c := by
    induction c using Quotient.inductionOn with
    | _ j => exact Quotient.sound (show (twoOdd n).iso.r i j from trivial)
  funext c
  change (∑ i with (twoOdd n).classOf i = c, z Bool i) = 0
  rw [Finset.filter_true_of_mem (fun i _ => h i c), Fintype.sum_bool]
  exact CharTwo.add_self_eq_zero 1

example (n : ℕ) : (oneOdd n).collapse (z Unit) = z (oneOdd n).Class := by
  funext c
  induction c using Quotient.inductionOn with
  | _ i =>
    cases i
    simp [GoodFamily.collapse, GoodFamily.classOf, z]

example (n : ℕ) (h : EvenComparisonStatement.{0}) :
    Function.Surjective ((twoOdd n).evenDet (by
      simp [GoodFamily.det, dimParity, twoOdd, z, CharTwo.add_self_eq_zero])) :=
  (h (twoOdd n) (by
    simp [GoodFamily.det, dimParity, twoOdd, z, CharTwo.add_self_eq_zero])).2.mpr
      ⟨true, n, rfl⟩

example (n : ℕ) (h : SpComparisonStatement.{0}) :
    ∃ E : (oneOdd n).Sp ≃ₗ[ZMod 2] (oneOdd n).Full, ∀ x, E x = (oneOdd n).spMap x :=
  h (oneOdd n) (by simp [GoodFamily.det, dimParity, oneOdd, z, CharTwo.two_eq_zero])

end Examples
end Langlands.Endoscopy.Packet
