import Langlands.Endoscopy.Real.UnitarySingleField
import Langlands.Endoscopy.Real.MixedUnitaryAlternant
import Langlands.Endoscopy.Real.CompactExtremalRestriction
import Mathlib.Data.Fin.Tuple.Sort

/-! # From prescribed unitary characters to separated compact weights -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.Unitary

open CompactExtremal
open scoped Classical

universe u

/-- A gap parameter for the doubled weights in `Datum.Profile.Gap`. -/
def compactBound (n : ℕ) : ℕ := 2 * Fintype.card (Slot n (clearingPower n))

private def descending {n : ℕ} (w : Weight n) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => -w i)

private theorem strict_descending {n : ℕ} {w : Weight n} (hw : Function.Injective w) :
    StrictAnti (w ∘ descending w) := by
  intro i j hij
  have h : -w (descending w i) ≤ -w (descending w j) :=
    Tuple.monotone_sort (fun i => -w i) hij.le
  exact lt_of_le_of_ne (neg_le_neg_iff.mp h)
    (fun he => hij.ne ((descending w).injective (hw he.symm)))

namespace Datum.Profile

variable {D : Datum} (p : D.Profile)

private theorem rank_sign (b : Bool) :
    (-1 : ℂ) ^ (((D.n b : ℕ) : ℤ) - 1) = (-1 : ℂ) ^ ((D.n b : ℕ) - 1) := by
  have h := (D.n b).pos
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ (D.n b : ℕ)), zpow_natCast]

private theorem standard_even (b : Bool) (i : Fin (D.n b)) :
    Even (p.m b i - (((D.n b : ℕ) : ℤ) - 1)) := by
  have h : (-1 : ℂ) ^ (p.m b i - (((D.n b : ℕ) : ℤ) - 1)) = 1 := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), rank_sign, p.standard, div_self (by simp)]
  rw [neg_one_zpow_eq_ite] at h
  split at h
  · assumption
  · norm_num at h

private theorem embedded_odd :
    Odd ((((D.n false : ℕ) : ℤ) - 1 + p.e false) - (((D.n true : ℕ) : ℤ) - 1 + p.e true)) := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  have h : (-1 : ℂ) ^ ((((D.n false : ℕ) : ℤ) - 1 + p.e false) -
      (((D.n true : ℕ) : ℤ) - 1 + p.e true)) = -1 := by
    rw [zpow_sub₀ hn, zpow_add₀ hn, zpow_add₀ hn, rank_sign, rank_sign, p.embedding,
      p.embedding, D.opposite, neg_div, div_self]
    exact mul_ne_zero (pow_ne_zero _ hn) (p.embedding true ▸ zpow_ne_zero _ hn)
  rw [neg_one_zpow_eq_ite] at h
  split at h
  · norm_num at h
  · exact Int.not_even_iff_odd.mp (by assumption)

/-- Sort the two standard images separately, retaining both embedding exponents. -/
def compactDatum : MixedUnitary.Datum (D.n false) (D.n true) where
  l := p.m false ∘ descending (p.m false)
  h := p.m true ∘ descending (p.m true)
  e := p.e false
  f := p.e true
  left := ⟨(D.n false).pos, strict_descending (p.discrete false), fun _ => p.standard_even _ _⟩
  right := ⟨(D.n true).pos, strict_descending (p.discrete true), fun _ => p.standard_even _ _⟩
  mixed := p.embedded_odd

private def blocks : Fin (D.n false) ⊕ Fin (D.n true) ≃ D.Index where
  toFun := Sum.elim (fun i => ⟨false, i⟩) (fun i => ⟨true, i⟩)
  invFun x := match x with
    | ⟨false, i⟩ => Sum.inl i
    | ⟨true, i⟩ => Sum.inr i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_ | _, i⟩ <;> rfl

private def blockIndex : Fin D.rank ≃ D.Index :=
  finSumFinEquiv.symm.trans ((blocks (D := D)).trans
    (Equiv.sigmaCongrRight fun b => descending (p.m b)))

private theorem block_weight (i : Fin D.rank) :
    p.compactDatum.weights i = p.weight (p.blockIndex i) := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := (D.n false : ℕ)) (n := (D.n true : ℕ))).surjective i
  change p.compactDatum.weights (finSumFinEquiv j) =
    p.weight ((Equiv.sigmaCongrRight fun b => descending (p.m b))
      (blocks (finSumFinEquiv.symm (finSumFinEquiv j))))
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j => rw [MixedUnitary.Datum.weights, finSumFinEquiv_apply_left, Fin.append_left]; rfl
  | inr j => rw [MixedUnitary.Datum.weights, finSumFinEquiv_apply_right, Fin.append_right]; rfl

/-- Sort both blocks together after twisting. -/
def compactWeights : Weight D.rank := p.compactDatum.weights ∘ descending p.compactDatum.weights

def compactIndex : Fin D.rank ≃ D.Index :=
  (descending p.compactDatum.weights).trans p.blockIndex

theorem compact_weight (i : Fin D.rank) : p.compactWeights i = p.weight (p.compactIndex i) :=
  p.block_weight _

theorem compact_ordered : p.compactDatum.Ordered p.compactWeights := by
  refine ⟨strict_descending ?_, descending p.compactDatum.weights, rfl⟩
  intro i j h
  exact p.blockIndex.injective (p.injective_weight
    ((p.block_weight i).symm.trans (h.trans (p.block_weight j))))

theorem compact_separated {t : ℕ} (h : p.Gap t) (ht : compactBound D.rank ≤ t) :
    Separated p.compactWeights (clearingPower D.rank) := by
  intro i j hij
  have hgap := h.2 _ _ (p.compactIndex.injective.ne hij.ne)
  rw [← p.compact_weight, ← p.compact_weight,
    abs_of_pos (sub_pos.mpr (p.compact_ordered.1 hij))] at hgap
  unfold compactBound at ht
  unfold gap
  omega

end Datum.Profile

variable {D : Datum} {P : D.Profile} {r t : ℕ} {F : Base.{u}} {A : F.Artin}
  {X : F.Characters D} {Q : F.Aux → D.Profile}

/-- The sorted angular weights evaluate the actual embedded lines at the auxiliary place. -/
theorem SphericalPrescription.compact (h : SphericalPrescription P r t A X Q)
    (ht : compactBound D.rank ≤ t) (a : F.Aux) :
    (Q a).compactDatum.Ordered (Q a).compactWeights ∧
    Separated (Q a).compactWeights (clearingPower D.rank) ∧
    ∃ e : Fin D.rank ≃ D.Index, ∀ i z,
      (X.μ (e i)).eval (F.archIn a z) = angularCharacter ((Q a).compactWeights i) z := by
  refine ⟨(Q a).compact_ordered, (Q a).compact_separated (h.gap a) ht, ?_⟩
  obtain ⟨ρ, hμ⟩ := h.realized.matchesProfile.2.1
  let e : Equiv.Perm D.Index := Equiv.sigmaCongrRight (ρ a)
  refine ⟨(Q a).compactIndex.trans e.symm, fun i z => ?_⟩
  have hp : F.profileAt P Q a = Q a := dite_eq_right a.property
  rw [(hμ _).2.1 a z, (Q a).compact_weight]
  change angularCharacter ((F.profileAt P Q a).weight (e (e.symm ((Q a).compactIndex i)))) z = _
  rw [hp, e.apply_symm_apply]

end Langlands.Endoscopy.Real.Unitary
