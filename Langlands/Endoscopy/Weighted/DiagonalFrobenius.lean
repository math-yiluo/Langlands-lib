import Langlands.Endoscopy.Weighted.DiagonalInertia

/-! # Special values of Frobenius in the diagonal covering -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] {P : DiagonalPencil k K n} {s : Bool}

namespace FibrePoint
variable (o : P.FibrePoint s)

/-- The closed point on the quotient chart below a branch. -/
def basePlace : Ideal (P.deckFixed s) := RingHom.ker o.fixedResidue

omit [NeZero n] in
theorem mem_basePlace {a : P.deckFixed s} : a ∈ o.basePlace ↔ o.fixedResidue a = 0 := Iff.rfl

omit [NeZero n] in
theorem basePlace_eq_under : o.basePlace = o.place.under (P.deckFixed s) := by
  ext
  rfl

instance basePlace_isMaximal : o.basePlace.IsMaximal := by
  rw [o.basePlace_eq_under]
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal o.place

variable {o}

/-- A branch with free joint Galois and deck orbit has full residue field downstairs. -/
def Free.baseResidueEquiv (ho : o.Free) : (P.deckFixed s ⧸ o.basePlace) ≃ₐ[k] K :=
  Ideal.quotientKerAlgEquivOfSurjective ho.fixedResidue_surjective

@[simp] theorem Free.baseResidueEquiv_mk (ho : o.Free) (a : P.deckFixed s) :
    ho.baseResidueEquiv (Ideal.Quotient.mk o.basePlace a) = o.fixedResidue a :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ _

theorem Free.deckFrob_eq_one (ho : o.Free) : P.deckFrob s o.place = 1 := by
  apply P.deckFrob_eq
  intro x
  change o.residue ((1 : rootsOfUnity n K) • x -
    x ^ Nat.card (P.deckFixed s ⧸ o.place.under (P.deckFixed s))) = 0
  let _ := Fintype.ofFinite K
  rw [one_smul, map_sub, map_pow, ← o.basePlace_eq_under, Nat.card_congr ho.baseResidueEquiv.toEquiv,
    Nat.card_eq_fintype_card, _root_.FiniteField.pow_card, sub_self]

end FibrePoint

theorem mem_range_of_arithmetic_fixed {x : K} (hx : arithmetic k K x = x) :
    x ∈ Set.range (algebraMap k K) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  obtain ⟨i, rfl⟩ := arithmetic_generates k K σ
  suffices ∀ j : ℕ, (arithmetic k K ^ j) x = x from this i
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]

variable (P s)

theorem marked_base_surjective :
    Function.Surjective (Algebra.ofId k (P.deckFixed s ⧸ (P.markedPoint s).basePlace)) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (P.markedPoint s).basePlace y
  have h : arithmetic k K ((P.markedPoint s).fixedResidue a) =
      (P.markedPoint s).fixedResidue a := by
    change arithmetic k K (P.marked s a.val) = P.marked s a.val
    rw [P.frobenius_marked, a.property]
  obtain ⟨c, hc⟩ := mem_range_of_arithmetic_fixed h
  refine ⟨c, ?_⟩
  change algebraMap k (P.deckFixed s ⧸ (P.markedPoint s).basePlace) c = _
  rw [← (Ideal.Quotient.mkₐ k (P.markedPoint s).basePlace).commutes c]
  apply Ideal.Quotient.eq.mpr
  rw [FibrePoint.mem_basePlace, map_sub, AlgHom.commutes, hc, sub_self]

/-- The quotient has rational residue at both marked branches. -/
def markedBaseEquiv : k ≃ₐ[k] (P.deckFixed s ⧸ (P.markedPoint s).basePlace) :=
  AlgEquiv.ofBijective (Algebra.ofId k _) ⟨(Algebra.ofId k _).injective, P.marked_base_surjective s⟩

theorem deckFrob_marked :
    P.deckFrob s (P.markedPoint s).place = P.multiplier s := by
  apply P.deckFrob_eq
  intro x
  change P.marked s (P.rationalDeck s (P.multiplier s) x -
    x ^ Nat.card (P.deckFixed s ⧸ (P.markedPoint s).place.under (P.deckFixed s))) = 0
  rw [map_sub, map_pow, ← (P.markedPoint s).basePlace_eq_under,
    ← Nat.card_congr (P.markedBaseEquiv s).toEquiv,
    ← P.frobenius_marked, arithmetic_apply, sub_self]

end Langlands.Endoscopy.Weighted.DiagonalPencil
